-- Prove2me | Theorems.hex_5f.hex_16.Thm_Airr_86VV0F_OV97_denU_pos
-- name    : Airr_86VV0F.OV97.denU_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:35:44.021215+00:00
-- url     : https://prove2.me/theorems/5f1656d9-ccc0-566d-ae8f-69344dd9c1f0
-- title:
--   Den U pos (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.denU_pos` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L1022-L1025

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.denU_pos (n m : Int) (hn : 4 ≤ n) (hm : 0 ≤ m) : 0 < denU n m := by sorry
