-- Prove2me | Theorems.hex_79.hex_14.Thm_OV96_singular_both_coeffs_equal_comb
-- name    : OV96.singular_both_coeffs_equal_comb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:14:17.732946+00:00
-- url     : https://prove2.me/theorems/79145a98-5ad8-528e-ba53-e57e52568998
-- title:
--   Singular both coeffs equal comb: Both diagonal and off-diagonal sums in M_{n-1,k} + M_{n-1,n-k} equal C(n-2, k-1):
-- statement:
--   Both diagonal and off-diagonal sums in M_{n-1,k} + M_{n-1,n-k} equal C(n-2, k-1):
--       for m = n - 3 >= 0 and 0 <= j <= m (with k = j + 2, so 2 <= k <= n - 2):
--       C(m, j+1) + C(m, m - j) = C(m+1, j+1) and C(m, j) + C(m, m - j - 1) = ... wait:
--       With m = n - 3, r1 = k = j + 2, r2 = n - k = m + 1 - j:
--       * diag coeff sum: C(m, j+1) + C(m, m - j) = C(m, j+1) + C(m, j) = C(m+1, j+1) = C(n-2, k-1).
--       * offdiag coeff sum: C(m, j) + C(m, m - j - 1) ... wait: r2 - 2 = n - k - 2 = (m+3) - (j+2) - 2 = m - 1 - j?
--       Let's check for n = 5 (m = 2), k = 2 (j = 0):
--       M_{4,2} has diag C(2,1)=2, offdiag C(2,0)=1; M_{4,3} has diag C(2,2)=1, offdiag C(2,1)=2!
--       Sum of diag = 2 + 1 = 3 = C(3,1); sum of offdiag = 1 + 2 = 3 = C(3,1)!
--       In general, r2 - 1 = n - k - 1 = m + 2 - k = m - j, and r2 - 2 = m - 1 - j? No, k = j + 1:
--       r1 - 1 = j, r1 - 2 = j - 1; r2 - 1 = n - k - 1 = m + 2 - (j+1) = m + 1 - j (too big? m = n-3 => n-1 = m+2, so r2 = m+3-k = m+2-j, r2-1 = m+1-j, r2-2 = m-j).
--       Let's write cleanly with p = k - 2 >= 0, q = n - k - 2 >= 0 (so m = n - 3 = p + q + 1):
--       * r1 = p + 2, r2 = q + 2, n - 2 = p + q + 2, m = p + q + 1:
--       * diag sum = C(p+q+1, p+1) + C(p+q+1, q+1) = C(p+q+2, p+1)!
--       * offdiag sum = C(p+q+1, p) + C(p+q+1, q) = C(p+q+2, p+1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV96.singular_both_coeffs_equal_comb` from `lean/OV96CompoundAdjugateResistanceImmanant.lean` (`ARR-2026-5VQKAX70R19A8TP6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Master Compound-Adjugate Loewner Positivity, Exact 2(n-1)/n Sharp All-n Two-Column and Hook Immanant Dominance via Hermitian Effective Resistance, and Unconditi", AIRR.SCIENCE record ARR-2026-5VQKAX70R19A8TP6, https://airr.science/papers/ARR-2026-5VQKAX70R19A8TP6/ — lean/OV96CompoundAdjugateResistanceImmanant.lean#L262-L290

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem OV96.singular_both_coeffs_equal_comb (p q : Nat) :
    (choose (p + q + 1) (p + 1) + choose (p + q + 1) (q + 1) = choose (p + q + 2) (p + 1)) ∧
    (choose (p + q + 1) p + choose (p + q + 1) q = choose (p + q + 2) (p + 1)) := by sorry
