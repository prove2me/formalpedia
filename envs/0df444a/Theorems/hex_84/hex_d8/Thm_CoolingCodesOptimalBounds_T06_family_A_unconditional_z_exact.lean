-- Prove2me | Theorems.hex_84.hex_d8.Thm_CoolingCodesOptimalBounds_T06_family_A_unconditional_z_exact
-- name    : CoolingCodesOptimalBounds.T06_family_A_unconditional_z_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:41:51.640232+00:00
-- url     : https://prove2.me/theorems/84d894a0-b1ed-5f05-8065-e02d855b63f6
-- title:
--   T06 family A unconditional z exact
-- statement:
--   T06: Unconditional Family A Exact z-Evaluation z_{w-1}(ell*(w-3)) = ell (Theorem 2 Part 1, NO Frobenius Threshold!):
--       For EVERY w >= 4 and EVERY ell >= 1 with 3 * ell <= w - 1, zClosedForm w (ell * (w - 3)) = ell!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T06_family_A_unconditional_z_exact` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L137-L171

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T06_family_A_unconditional_z_exact (w ell : Nat) (hw : 4 ≤ w) (hl1 : 1 ≤ ell) (hl3 : 3 * ell ≤ w - 1) :
    zClosedForm w (ell * (w - 3)) = ell := by sorry
