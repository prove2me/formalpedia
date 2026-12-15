-- Prove2me | Theorems.hex_7d.hex_da.Thm_XYSort_integer_bilinear_formula
-- name    : XYSort.integer_bilinear_formula
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T22:20:25.349526+00:00
-- url     : https://prove2.me/theorems/7dda3a81-2871-502d-a5df-b0c499b8cb93
-- title:
--   A fixed integer bilinear formula for the dyadic matrix products in $X+Y$ sorting
-- statement:
--   There is a fixed block size $n\ge 2$, a positive integer $D$, and three integer coefficient arrays $U,V,W$ giving a bilinear formula for $DXY$ using $r$ scalar products of linear forms, where $r^5<n^{12}$. For every two integer $n\times n$ matrices $X,Y$ the formula is
--   $$D(XY)_{ij}=\sum_{t=1}^r \left(\sum_p U_{tp}X_p\right)\left(\sum_p V_{tp}Y_p\right)W_{t,ij}.$$
--   Here $p$ ranges over all matrix positions. This is the fixed formula needed in Appendix A.5 before recursion and bit-cost accounting.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, Appendix A.5, p. 21, first paragraph, the fixed rational bilinear algorithm after clearing denominators. Uses the proved Coppersmith–Winograd exponent bound.

import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem XYSort.integer_bilinear_formula : ∃ (n r D : ℕ) (U V W : Fin r → (Fin n × Fin n) → ℤ),
      2 ≤ n ∧ r^5 < n^12 ∧ 0 < D ∧
      ∀ (x y : Fin n × Fin n → ℤ) (i j : Fin n),
        (D:ℤ) * (∑ k, x (i,k)*y (k,j)) =
          ∑ t, (∑ p, U t p * x p) * (∑ p, V t p * y p) * W t (i,j) := by sorry
