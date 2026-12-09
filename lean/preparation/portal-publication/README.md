# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting Ferrers boards in an m-level rook-equivalence class (Barrese–Loehr–Remmel–Sagan, §6.2)

## Original statement

    For every positive integer $m$ and Ferrers board $B$, determine the number $K_m(B)$ of Ferrers boards $A$ such that $r_{k,m}(A)=r_{k,m}(B)$ for every $k\ge 0$, where $r_{k,m}(A)$ counts $k$-rook placements on $A$ with at most one rook per column and per level.
    
    Establish the following formula for every integer $N\ge |B|+1$, where $|B|$ is the number of cells of $B$. Let $(d_0,\ldots,d_{N-1})$ be the list of nonempty level sizes of $B$, read from top to bottom and padded on the left with zeros. Write $z_i=mi-d_i$. Take all distinct permutations $a=(a_0,\ldots,a_{N-1})$ of this list of roots $z$, retaining those with $a_0=0$ and nonnegative weakly increasing decoded heights $mi-a_i$. For each adjacent pair $a_i,a_{i+1}$ with neither entry divisible by $m$, also require $\lfloor a_{i+1}/m\rfloor\le\lfloor a_i/m\rfloor$. Let $c_a$ be the list of decoded heights after deleting the leading zeros. Then
    $$K_m(B)=\sum_a W_m(c_a).$$
    
    For an input list $c$ with positive entries, reverse it to obtain $b$ and let $U$ be the first entry of $b$, or zero when $b$ is empty. Define the Gaussian polynomials by $G(n,0)=1$, $G(0,k+1)=0$, and
    $$G(n+1,k+1)=G(n,k+1)+q^{\max(n-k,0)}G(n,k).$$
    For $0\le u,v\le U$, set $T_h(u,v)=0$ unless $v\le u$ and $mv\le h$. In the allowed case set $T_h(u,v)=[q^{h-mv}]G(u-v+m-1,m-1)$. Use the recurrence
    $$F([],u)=1,\qquad F(h::s,u)=\sum_{v=0}^{U} T_h(u,v)F(s,v),\qquad W_m(c)=F(b,U),$$
    where $h::s$ is the list with first entry $h$ and remaining entries $s$. Set $W_m(c)=0$ if $c$ contains any zero entry.

## Source or original work

    Kenneth Barrese, Nicholas Loehr, Jeffrey Remmel, and Bruce E. Sagan, Bijections on m-level Rook Placements, arXiv:1508.05944v1 (24 August 2015). §6.2, Open Problems, p. 21, first paragraph, second sentence.

## Definitions and assumptions

    Represent each Ferrers shape once by its weakly increasing list of positive column heights, including the empty list. The columns share a bottom edge. Levels are successive blocks of $m$ rows counted upward from that edge. A placement is a subset of cells. The count ranges over all Ferrers shapes, of arbitrary width and height. Leading zero columns serve as auxiliary padding.
