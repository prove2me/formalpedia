-- Prove2me | Theorems.hex_72.hex_70.Thm_Airr_86VV0F_OV97_lower_envelope_step_defect
-- name    : Airr_86VV0F.OV97.lower_envelope_step_defect
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:35:20.590291+00:00
-- url     : https://prove2.me/theorems/7270a7bc-5561-5f76-ae1c-a9c8fcd0c050
-- title:
--   Lower envelope step defect (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.lower_envelope_step_defect` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L817-L877

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.lower_envelope_step_defect (n m : Int) :
    (n * n - m * n) * denL n m * denL n (m - 2) +
    m * (m - 1) * numL n (m - 2) * denL n m -
    n * n * numL n m * denL n (m - 2) =
    2 * m * (m - 1) * (n - m) * n := by sorry
