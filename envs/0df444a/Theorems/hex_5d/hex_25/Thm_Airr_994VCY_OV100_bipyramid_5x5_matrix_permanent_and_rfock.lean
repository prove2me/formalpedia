-- Prove2me | Theorems.hex_5d.hex_25.Thm_Airr_994VCY_OV100_bipyramid_5x5_matrix_permanent_and_rfock
-- name    : Airr_994VCY.OV100.bipyramid_5x5_matrix_permanent_and_rfock
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:23:20.96921+00:00
-- url     : https://prove2.me/theorems/5d2596af-d56b-5770-b111-afbf94162c58
-- title:
--   Bipyramid 5x5 matrix permanent and rfock: Matrix-level Lean 4 certification of the regular triangular bipyramid equality:
-- statement:
--   Matrix-level Lean 4 certification of the regular triangular bipyramid equality:
--       directly computes all 120 S_5 terms of per(Y_bipy) = 768 and S(Y_bipy) = 2496 over Z[omega],
--       proving R_Fock(Y_bipy) = 5 - 2496/768 = 7/4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.bipyramid_5x5_matrix_permanent_and_rfock` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L1026-L1033

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.bipyramid_5x5_matrix_permanent_and_rfock :
    perm5E Y_bipy = ⟨768, 0⟩ ∧
    S5E Y_bipy = ⟨2496, 0⟩ ∧
    4 * (5 * 768 - 2496) = 7 * 768 := by sorry
