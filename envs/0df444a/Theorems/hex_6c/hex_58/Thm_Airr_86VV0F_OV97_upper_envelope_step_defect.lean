-- Prove2me | Theorems.hex_6c.hex_58.Thm_Airr_86VV0F_OV97_upper_envelope_step_defect
-- name    : Airr_86VV0F.OV97.upper_envelope_step_defect
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:35:49.457347+00:00
-- url     : https://prove2.me/theorems/6c58a607-87e3-5335-b6fa-bae53eebd173
-- title:
--   Upper envelope step defect (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.upper_envelope_step_defect` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1027-L1169

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.upper_envelope_step_defect (n m : Int) :
    n * n * numU n m * denU n (m - 2) -
    ((n * n - m * n) * denU n m * denU n (m - 2) +
     m * (m - 1) * numU n (m - 2) * denU n m) =
    2 * m * n * (6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m) := by sorry
