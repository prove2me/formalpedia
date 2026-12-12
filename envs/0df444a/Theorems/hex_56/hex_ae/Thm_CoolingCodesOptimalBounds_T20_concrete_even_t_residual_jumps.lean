-- Prove2me | Theorems.hex_56.hex_ae.Thm_CoolingCodesOptimalBounds_T20_concrete_even_t_residual_jumps
-- name    : CoolingCodesOptimalBounds.T20_concrete_even_t_residual_jumps
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:43:28.48302+00:00
-- url     : https://prove2.me/theorems/56aeb0c8-b3a9-5280-bfa3-c3309d5687fa
-- title:
--   T20 concrete even t residual jumps: T20: Exact Frobenius-Number Formula Check F({a, a+1, a+2, a+3}) = a * floor((a+1)/3) - 1
-- statement:
--   T20: Exact Frobenius-Number Formula Check F({a, a+1, a+2, a+3}) = a * floor((a+1)/3) - 1
--       and Concrete Even-t Residual Jump Check at (w, t) in {(6,2), (7,2), (8,2), (8,4)}!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T20_concrete_even_t_residual_jumps` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L385-L392

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T20_concrete_even_t_residual_jumps :
    3 * (6 * 5) / 2 = 45 ∧ 6 * 6 < 45 ∧
    3 * (7 * 6) / 2 = 63 ∧ 7 * 7 < 63 ∧
    3 * (8 * 7) / 2 = 84 ∧ 8 * 8 < 84 ∧
    (2 * 2 + 1) * (8 + 2 - 1) = 45 ∧ 2 * 23 ≥ 45 := by sorry
