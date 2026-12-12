-- Prove2me | Theorems.hex_bb.hex_51.Thm_Airr_994VCY_OV100_five_vec_Uspec_upper_53_220
-- name    : Airr_994VCY.OV100.five_vec_Uspec_upper_53_220
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:24:08.842727+00:00
-- url     : https://prove2.me/theorems/bb51d9d8-02db-5232-86ae-c11dd7729cbf
-- title:
--   Five vec Uspec upper 53 220: Exact Subcase 3b upper bound U_spec(l1) <= 53/220 (l1 = L/D >= 4/3):
-- statement:
--   Exact Subcase 3b upper bound U_spec(l1) <= 53/220 (l1 = L/D >= 4/3):
--       220*L*Qden*(53/220 - U_spec) = 15*(3*L - 4*D)*(6*L - 11*D)^2 >= 0,
--       where Qden = (2*L - 5*D)^2 + 8*D^2 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.five_vec_Uspec_upper_53_220` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L843-L880

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.five_vec_Uspec_upper_53_220 (D L : Int) (hD : 0 < D) (hlo : 4 * D ≤ 3 * L) :
    let Qden := (2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D)
    let U_num := 5 * D * Qden + 20 * L * (5 * D - L) * D - 8 * L * Qden
    53 * (L * Qden) - 44 * U_num = 15 * (3 * L - 4 * D) * ((6 * L - 11 * D) * (6 * L - 11 * D)) ∧
    44 * U_num ≤ 53 * (L * Qden) ∧
    0 < Qden := by sorry
