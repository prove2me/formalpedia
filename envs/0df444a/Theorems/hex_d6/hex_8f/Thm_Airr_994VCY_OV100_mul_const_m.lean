-- Prove2me | Theorems.hex_d6.hex_8f.Thm_Airr_994VCY_OV100_mul_const_m
-- name    : Airr_994VCY.OV100.mul_const_m
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:21:01.772426+00:00
-- url     : https://prove2.me/theorems/d68f9034-0acd-588a-abc6-4b958c44c3d3
-- title:
--   Mul const m (ARR-2026-5PAZ6KP6JP994VCY)
-- statement:
--   Formalized theorem `Airr_994VCY.OV100.mul_const_m` from **Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor** (`ARR-2026-5PAZ6KP6JP994VCY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L40-L40

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.mul_const_m (x k y : Int) : x * (k * y) = k * (x * y) := by sorry
