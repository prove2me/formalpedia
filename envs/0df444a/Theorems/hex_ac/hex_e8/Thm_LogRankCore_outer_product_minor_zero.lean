-- Prove2me | Theorems.hex_ac.hex_e8.Thm_LogRankCore_outer_product_minor_zero
-- name    : LogRankCore.outer_product_minor_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:10:13.67526+00:00
-- url     : https://prove2.me/theorems/ace8733f-557e-54bc-8c95-3beeb7cddeab
-- title:
--   Outer product minor zero: Theorem 2 (Universal Rank-1 Outer-Product 2x2 Determinant Vanishing):
-- statement:
--   Theorem 2 (Universal Rank-1 Outer-Product 2x2 Determinant Vanishing):
--       For ANY index types X, Y and ANY vectors u : X -> Int, v : Y -> Int,
--       the outer-product matrix M(x, y) := u(x) * v(y) has ZERO 2x2 determinant on
--       EVERY 2x2 submatrix (x1, x2) x (y1, y2):
--         M(x1, y1) * M(x2, y2) - M(x1, y2) * M(x2, y1) = 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankCore.outer_product_minor_zero` from `lean/LogRankCore.lean` (`ARR-2026-16CA0GVRBP95WSCZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact-Rational Certificates for Google Research Cogentic's O(r^(1/2 - 5e-6)) Log-Rank Conjecture Proof", AIRR.SCIENCE record ARR-2026-16CA0GVRBP95WSCZ, https://airr.science/papers/ARR-2026-16CA0GVRBP95WSCZ/ (DOI: 10.5281/zenodo.24645650) â€” lean/LogRankCore.lean#L63-L85

import Definitions.hex_ed.hex_ff.Def_LogRankCore_95WSCZ

open LogRankCore

theorem LogRankCore.outer_product_minor_zero {X Y : Type} (u : X → Int) (v : Y → Int)
    (x1 x2 : X) (y1 y2 : Y) :
    (u x1 * v y1) * (u x2 * v y2) - (u x1 * v y2) * (u x2 * v y1) = 0 := by sorry
