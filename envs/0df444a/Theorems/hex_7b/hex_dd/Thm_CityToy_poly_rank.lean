-- Prove2me | Theorems.hex_7b.hex_dd.Thm_CityToy_poly_rank
-- name    : CityToy.poly_rank
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T14:44:42.070121+00:00
-- url     : https://prove2.me/theorems/7bdd586a-185c-5a20-a934-1765521c6de5
-- title:
--   Polynomial samples are rank deficient
-- statement:
--   Let $F$ be a finite field with $q$ elements and let $d,m$ satisfy $d+2\le q$. For every permutation $\pi$ of $F\times F$ and all coefficient vectors $c\in(F^{d+1})^m$,
--   $$\operatorname{rank}\ \mathrm{incidence}\bigl(\mathrm{polySamples}_{d,m}(\pi,c)\bigr)\ <\ q^2-q+1.$$
--
--   This is the structural half of the rank attack: the permuted graphs of low-degree polynomials always span a proper subspace of the span of all permuted graphs, which has dimension $q^2-q+1$.
-- source:
--   K. Blackwell, M. Wootters, A Note on the Permuted Puzzles Toy Conjecture, https://arxiv.org/abs/2108.07885 (rank attack); E. Boyle, J. Holmgren, F. Ma, M. Weiss, On the Security of Doubly Efficient PIR, https://eprint.iacr.org/2021/1113 (independent attack); E. Boyle, Y. Ishai, R. Pass, M. Wootters, Can We Access a Database Both Locally and Privately?, TCC 2017, https://eprint.iacr.org/2017/567 (Toy Conjecture 4.6)

import Definitions.hex_d5.hex_ca.Def_CityToy

namespace CityToy

/-- **Polynomial samples are rank deficient.** If `d + 2 ≤ q = |F|`, then for every permutation
`π` of `F × F` and all polynomials of degree `≤ d`, the incidence matrix of the permuted
graphs has rank below `q² - q + 1`. In unpermuted coordinates the kernel contains the
`(q-1)`-dimensional space of vectors `v(α,β) = w α` with `∑ w = 0`, and also `v(α,β) = β`,
since `∑ₓ p(x) = 0` when `deg p < q - 1`; the permuted matrix has the same rank. -/
theorem poly_rank {F : Type} [Field F] [Fintype F] [DecidableEq F] {d m : ℕ}
    (hd : d + 2 ≤ Fintype.card F) (w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F)) :
    (incidence F (polySamples F d m w)).rank < Fintype.card F ^ 2 - Fintype.card F + 1 := by
  sorry

end CityToy
