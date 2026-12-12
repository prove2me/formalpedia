-- Prove2me | Theorems.hex_a5.hex_6a.Thm_Airr_86VV0F_OV97_equicorr_perm_upper_small
-- name    : Airr_86VV0F.OV97.equicorr_perm_upper_small
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:36:02.163271+00:00
-- url     : https://prove2.me/theorems/a56a8e0c-2568-5fb9-86b3-55564abe193f
-- title:
--   Equicorr perm upper small (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.equicorr_perm_upper_small` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1310-L1319

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.equicorr_perm_upper_small :
    (8 * 2 * scaledI 3 1 < (4 * 3 - 1) * 3 ^ 1) ∧
    (8 * 3 * scaledI 4 2 = (4 * 4 - 1) * 4 ^ 2) ∧
    (8 * 4 * scaledI 5 3 < (4 * 5 - 1) * 5 ^ 3) ∧
    (8 * 5 * scaledI 6 4 < (4 * 6 - 1) * 6 ^ 4) ∧
    (8 * 6 * scaledI 7 5 < (4 * 7 - 1) * 7 ^ 5) ∧
    (8 * 7 * scaledI 8 6 < (4 * 8 - 1) * 8 ^ 6) ∧
    (8 * 8 * scaledI 9 7 < (4 * 9 - 1) * 9 ^ 7) ∧
    (8 * 9 * scaledI 10 8 < (4 * 10 - 1) * 10 ^ 8) := by sorry
