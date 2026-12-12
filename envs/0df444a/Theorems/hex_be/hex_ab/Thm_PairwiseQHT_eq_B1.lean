-- Prove2me | Theorems.hex_be.hex_ab.Thm_PairwiseQHT_eq_B1
-- name    : PairwiseQHT.eq_B1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:10.386485+00:00
-- url     : https://prove2.me/theorems/beabe0b6-ae67-5701-9406-0c4c3c7d347e
-- title:
--   Eq. (B1) — scalar inequality x²Σ2c_jc_k/(y_j+y_k) − 2x + Σy_jc_j ≥ Σ(x − y_j)²c_j/(x + y_j)
-- statement:
--   Let $(y_j)$, $(c_j)$ be finitely many reals with $y_j>0$, $c_j\ge0$ and $\sum_jc_j=1$. Then for every $x\ge0$,
--   $$x^2\sum_{j,k}\frac{2c_jc_k}{y_j+y_k}-2x+\sum_jy_jc_j\ \ge\ \sum_j\frac{(x-y_j)^2}{x+y_j}\,c_j.$$
--
--   Differences from the source: none.
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Eq. (B1) (Appendix B, scalar inequality), p. 7

import Mathlib

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Eq. (B1) (Appendix B), p. 7: for `y_j > 0`, `c_j ≥ 0` with
`Σ_j c_j = 1` and every `x ≥ 0`,
`x² Σ_{jk} 2c_jc_k/(y_j + y_k) − 2x + Σ_j y_jc_j ≥ Σ_j (x − y_j)²/(x + y_j) c_j`. -/
theorem eq_B1 {J : Type*} [Fintype J] (y c : J → ℝ) (hy : ∀ j, 0 < y j) (hc : ∀ j, 0 ≤ c j)
    (hc1 : ∑ j, c j = 1) (x : ℝ) (hx : 0 ≤ x) :
    ∑ j, (x - y j) ^ 2 / (x + y j) * c j ≤
      x ^ 2 * ∑ j, ∑ k, 2 * c j * c k / (y j + y k) - 2 * x + ∑ j, y j * c j := by sorry
