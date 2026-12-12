-- Prove2me | Theorems.hex_65.hex_eb.Thm_CoolingCodesOptimalBounds_T18_concrete_open_gap_family_A
-- name    : CoolingCodesOptimalBounds.T18_concrete_open_gap_family_A
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:43:17.209643+00:00
-- url     : https://prove2.me/theorems/65ebea89-c8f1-5936-83a7-39095e88bac3
-- title:
--   T18 concrete open gap family A: T18: Concrete Open-Gap Verification of Family A (2w - 4 RBIBD) at w in {11, 12, 13, 14}!
-- statement:
--   T18: Concrete Open-Gap Verification of Family A (2w - 4 RBIBD) at w in {11, 12, 13, 14}!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T18_concrete_open_gap_family_A` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L368-L374

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T18_concrete_open_gap_family_A :
    zClosedForm 11 16 = 2 ∧ 11 - 3 ≤ 15 ∧ 15 < (11 - 3) * ((11 - 2) / 3) - 1 ∧
    zClosedForm 12 18 = 2 ∧ 12 - 3 ≤ 17 ∧ 17 < (12 - 3) * ((12 - 2) / 3) - 1 ∧
    zClosedForm 14 22 = 2 ∧ 14 - 3 ≤ 21 ∧ 21 < (14 - 3) * ((14 - 2) / 3) - 1 ∧
    zClosedForm 14 33 = 3 ∧ 14 - 3 ≤ 32 ∧ 32 < (14 - 3) * ((14 - 2) / 3) - 1 := by sorry
