-- Prove2me | Theorems.hex_6a.hex_15.Thm_CoolingCodesOptimalBounds_T03_z_closed_form_attained
-- name    : CoolingCodesOptimalBounds.T03_z_closed_form_attained
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:41:28.394156+00:00
-- url     : https://prove2.me/theorems/6a152306-fda1-5b1e-8532-7335a8616d29
-- title:
--   T03 z closed form attained: T03: Exact Attainment of zClosedForm at q = p or q = p + 1 (Theorem 1 Attainment!):
-- statement:
--   T03: Exact Attainment of zClosedForm at q = p or q = p + 1 (Theorem 1 Attainment!):
--       For ALL w >= 4 and ALL x >= 0, zClosedForm w x = min (intervalDist w p x) (intervalDist w (p + 1) x)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T03_z_closed_form_attained` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L57-L87

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T03_z_closed_form_attained (w x : Nat) (hw : 4 ≤ w) :
    let p := x / (w - 1)
    zClosedForm w x = min (intervalDist w p x) (intervalDist w (p + 1) x) := by sorry
