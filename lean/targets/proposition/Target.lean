import Mathlib

open scoped BigOperators

/-- A Ferrers shape is its weakly increasing list of positive column heights. -/
abbrev BarreseRookClass.PositiveColumns :=
  {b : List ℕ // b.SortedLE ∧ ∀ x ∈ b, 0 < x}

/-- Zero-based cell coordinates are ordered by row from the bottom, then column from the right. -/
noncomputable def BarreseRookClass.cells (b : BarreseRookClass.PositiveColumns) :
    Finset (ℕ × ℕ) :=
  (YoungDiagram.ofRowLens b.val.reverse b.property.1.reverse).transpose.cells

def BarreseRookClass.area (b : BarreseRookClass.PositiveColumns) : ℕ :=
  b.val.sum

/-- Distinct rooks occupy distinct columns and distinct bottom-aligned levels. -/
def BarreseRookClass.Nonattacking (m : ℕ) (p : Finset (ℕ × ℕ)) : Prop :=
  (p : Set (ℕ × ℕ)).Pairwise fun x y => x.2 ≠ y.2 ∧ x.1 / m ≠ y.1 / m

noncomputable def BarreseRookClass.placements (m : ℕ) (b : BarreseRookClass.PositiveColumns)
    (k : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((BarreseRookClass.cells b).powersetCard k).filter (BarreseRookClass.Nonattacking m)

noncomputable def BarreseRookClass.rookCount (m : ℕ) (b : BarreseRookClass.PositiveColumns)
    (k : ℕ) : ℕ :=
  (BarreseRookClass.placements m b k).card

def BarreseRookClass.RookEquivalent (m : ℕ) (a b : BarreseRookClass.PositiveColumns) : Prop :=
  ∀ k : ℕ, BarreseRookClass.rookCount m a k = BarreseRookClass.rookCount m b k

abbrev BarreseRookClass.RookClass (m : ℕ) (b : BarreseRookClass.PositiveColumns) :=
  {a : BarreseRookClass.PositiveColumns // BarreseRookClass.RookEquivalent m a b}

/-- The cell count of the zero-based level p. -/
noncomputable def BarreseRookClass.columnLevel (m : ℕ) (b : BarreseRookClass.PositiveColumns)
    (p : ℕ) : ℕ :=
  ∑ j : Fin m, Fintype.card {i : Fin b.val.length // m * p + j.val < b.val[i.val]}

private theorem BarreseRookClass.zero_exists (m : ℕ) (b : BarreseRookClass.PositiveColumns) :
    ∃ p, BarreseRookClass.columnLevel m b p = 0 := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, by simp [BarreseRookClass.columnLevel]⟩
  refine ⟨b.val.sum, ?_⟩
  unfold BarreseRookClass.columnLevel
  apply Finset.sum_eq_zero
  intro j _
  apply Nat.eq_zero_of_not_pos
  intro hj
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp hj
  have hheight : b.val[i.val] ≤ b.val.sum := List.le_sum_of_mem (List.getElem_mem i.isLt)
  have hscale : b.val.sum ≤ m * b.val.sum := by
    simpa using Nat.mul_le_mul_right b.val.sum (show 1 ≤ m by omega)
  omega

noncomputable def BarreseRookClass.firstZero (m : ℕ) (b : BarreseRookClass.PositiveColumns) :
    ℕ :=
  Nat.find (BarreseRookClass.zero_exists m b)

/-- The ordered totals of the nonempty levels, from top to bottom. -/
noncomputable def BarreseRookClass.lOperator (m : ℕ) (b : BarreseRookClass.PositiveColumns) :
    List ℕ :=
  (List.ofFn (fun p : Fin (BarreseRookClass.firstZero m b) =>
    BarreseRookClass.columnLevel m b p.val)).reverse

noncomputable def BarreseRookClass.sourcePadding (m N : ℕ)
    (b : BarreseRookClass.PositiveColumns) : List ℕ :=
  List.replicate (N - (BarreseRookClass.lOperator m b).length) 0 ++
    BarreseRookClass.lOperator m b

noncomputable def BarreseRookClass.seedRoots (m N : ℕ) (b : BarreseRookClass.PositiveColumns)
    (i : Fin N) : ℤ :=
  (m : ℤ) * (i.val : ℤ) - ((BarreseRookClass.sourcePadding m N b).getD i.val 0 : ℤ)

def BarreseRookClass.heights (m : ℕ) {N : ℕ} (a : Fin N → ℤ) (i : Fin N) : ℤ :=
  (m : ℤ) * (i.val : ℤ) - a i

def BarreseRookClass.RootFloorCriterion (m : ℕ) {N : ℕ} (a : Fin N → ℤ) : Prop :=
  ∀ i j, j.val = i.val + 1 → a i % (m : ℤ) ≠ 0 → a j % (m : ℤ) ≠ 0 →
    a j / (m : ℤ) ≤ a i / (m : ℤ)

def BarreseRookClass.Admissible (m : ℕ) {N : ℕ} (a : Fin N → ℤ) : Prop :=
  (∀ i, i.val = 0 → a i = 0) ∧ (∀ i, 0 ≤ BarreseRookClass.heights m a i) ∧
    Monotone (BarreseRookClass.heights m a) ∧ BarreseRookClass.RootFloorCriterion m a

noncomputable def BarreseRookClass.rootPermutations {N : ℕ} (z : Fin N → ℤ) :
    Finset (Fin N → ℤ) :=
  (List.ofFn z).permutations.toFinset.image (fun l i => l.getD i.val 0)

/-- Each distinct admissible permutation of the roots is used once. -/
noncomputable def BarreseRookClass.indices (m : ℕ) {N : ℕ} (z : Fin N → ℤ) :
    Finset (Fin N → ℤ) := by
  classical
  exact (BarreseRookClass.rootPermutations z).filter (BarreseRookClass.Admissible m)

def BarreseRookClass.decode (m : ℕ) {N : ℕ} (a : Fin N → ℤ) (i : Fin N) : ℕ :=
  (BarreseRookClass.heights m a i).toNat

/-- Removing the leading zeros from admissible decoded heights gives the ordered level totals. -/
def BarreseRookClass.decodedColumns (m : ℕ) {N : ℕ} (a : Fin N → ℤ) : List ℕ :=
  (List.ofFn (BarreseRookClass.decode m a)).filter (fun x => x != 0)

/-- Gaussian binomials by the q-Pascal recurrence. -/
noncomputable def BarreseRookClass.gauss : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 =>
    BarreseRookClass.gauss a (b + 1) + Polynomial.X ^ (a - b) * BarreseRookClass.gauss a b

/-- Here r + 1 is the number of rows per level. -/
noncomputable def BarreseRookClass.transition (r U a : ℕ) (u v : Fin (U + 1)) : ℤ :=
  if v.val ≤ u.val ∧ (r + 1) * v.val ≤ a then
    (BarreseRookClass.gauss (u.val - v.val + r) r).coeff (a - (r + 1) * v.val) else 0

/-- Transfer across the prescribed levels, starting at the bottom. -/
noncomputable def BarreseRookClass.count (r U : ℕ) : List ℕ → Fin (U + 1) → ℤ
  | [], _ => 1
  | a :: as, u => ∑ v : Fin (U + 1),
      BarreseRookClass.transition r U a u v * BarreseRookClass.count r U as v

noncomputable def BarreseRookClass.weight (m : ℕ) (c : List ℕ) : ℤ := by
  classical
  exact if (∀ x ∈ c, 0 < x) then
    BarreseRookClass.count (m - 1) (c.reverse.getD 0 0) c.reverse
      ⟨c.reverse.getD 0 0, Nat.lt_succ_self _⟩ else 0

noncomputable def BarreseRookClass.formula (m N : ℕ) (b : BarreseRookClass.PositiveColumns) :
    ℤ :=
  ∑ a : ↥(BarreseRookClass.indices m (BarreseRookClass.seedRoots m N b)),
    BarreseRookClass.weight m (BarreseRookClass.decodedColumns m a.val)

/-- The entire m-level rook-equivalence class has the stated weighted root sum. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (b : BarreseRookClass.PositiveColumns) (N : ℕ),
    BarreseRookClass.area b + 1 ≤ N →
      (Nat.card (BarreseRookClass.RookClass m b) : ℤ) = BarreseRookClass.formula m N b
