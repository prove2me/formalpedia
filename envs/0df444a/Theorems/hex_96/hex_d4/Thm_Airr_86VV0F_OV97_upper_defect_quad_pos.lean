-- Prove2me | Theorems.hex_96.hex_d4.Thm_Airr_86VV0F_OV97_upper_defect_quad_pos
-- name    : Airr_86VV0F.OV97.upper_defect_quad_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:36:49.028319+00:00
-- url     : https://prove2.me/theorems/96d4db30-4eda-5fbf-bd6a-27b585a2b950
-- title:
--   Upper defect quad pos (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.upper_defect_quad_pos` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1171-L1188

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.upper_defect_quad_pos (n m : Int) (hm : 2 ≤ m) (hmn : m ≤ n - 2) :
    0 < 6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m := by sorry
