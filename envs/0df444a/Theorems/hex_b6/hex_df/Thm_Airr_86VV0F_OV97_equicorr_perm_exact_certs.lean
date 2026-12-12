-- Prove2me | Theorems.hex_b6.hex_df.Thm_Airr_86VV0F_OV97_equicorr_perm_exact_certs
-- name    : Airr_86VV0F.OV97.equicorr_perm_exact_certs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:36:07.934185+00:00
-- url     : https://prove2.me/theorems/b6df20a8-3e57-56f3-9d9b-811a40b89fe9
-- title:
--   Equicorr perm exact certs (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.equicorr_perm_exact_certs` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1391-L1397

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.equicorr_perm_exact_certs :
    (2 * scaledI 3 1 * 3 = 4 * 3 ^ 1) ∧
    (3 * scaledI 4 2 * 8 = 15 * 4 ^ 2) ∧
    (4 * scaledI 5 3 * 125 = 296 * 5 ^ 3) ∧
    (5 * scaledI 6 4 * 54 = 155 * 6 ^ 4) ∧
    (6 * scaledI 7 5 * 16807 = 56652 * 7 ^ 5) := by sorry
