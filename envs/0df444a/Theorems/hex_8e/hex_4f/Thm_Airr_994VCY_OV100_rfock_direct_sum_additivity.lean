-- Prove2me | Theorems.hex_8e.hex_4f.Thm_Airr_994VCY_OV100_rfock_direct_sum_additivity
-- name    : Airr_994VCY.OV100.rfock_direct_sum_additivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:21.842555+00:00
-- url     : https://prove2.me/theorems/8e4fdeb6-2bfa-557d-8cba-158401d1ddfd
-- title:
--   Rfock direct sum additivity: Exact direct-sum additivity of R_Fock(A oplus B) = R_Fock(A) + R_Fock(B) (cleared denominators)
-- statement:
--   Exact direct-sum additivity of R_Fock(A oplus B) = R_Fock(A) + R_Fock(B) (cleared denominators).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.rfock_direct_sum_additivity` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L592-L601

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.rfock_direct_sum_additivity (nA nB PA PB SA SB : Int) :
    (nA + nB) * (PA * PB) - (SA * PB + PA * SB) =
    (nA * PA - SA) * PB + PA * (nB * PB - SB) := by sorry
