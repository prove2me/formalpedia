-- Prove2me | Theorems.hex_6f.hex_e2.Thm_YMPolyakovPhase_contour_tail_monotone
-- name    : YMPolyakovPhase.contour_tail_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:00:54.018345+00:00
-- url     : https://prove2.me/theorems/6fe2350e-4e0b-5abb-b3f7-9d2eaea53aaa
-- title:
--   Contour tail monotone: Monotonicity of `k * r^k` for `k >= 2D` whenever `r <= 2D / (2D + 1)` (Theorem 5.1):
-- statement:
--   Monotonicity of `k * r^k` for `k >= 2D` whenever `r <= 2D / (2D + 1)` (Theorem 5.1):
--       `(k + 1) * r_num <= k * r_den`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMPolyakovPhase.contour_tail_monotone` from `src/lean/PolyakovPhaseCerts.lean` (`ARR-2026-5VB0J0CEGG8RE990`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Effective Polyakov-Loop Reduction, Dobrushin Screening Mass Gaps, and Dual-Reflection Peierls Deconfinement Phase Transitions in d-Dimensional SU(N) Latti", AIRR.SCIENCE record ARR-2026-5VB0J0CEGG8RE990, https://airr.science/papers/ARR-2026-5VB0J0CEGG8RE990/ (DOI: 10.5281/zenodo.24645238) — src/lean/PolyakovPhaseCerts.lean#L89-L116

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem YMPolyakovPhase.contour_tail_monotone (D k r_num r_den : Nat) (hk : k >= 2 * D)
    (hr : r_num * (2 * D + 1) <= 2 * D * r_den) :
    (k + 1) * r_num <= k * r_den := by sorry
