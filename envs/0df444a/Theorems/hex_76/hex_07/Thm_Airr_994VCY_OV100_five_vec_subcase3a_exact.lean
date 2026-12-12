-- Prove2me | Theorems.hex_76.hex_07.Thm_Airr_994VCY_OV100_five_vec_subcase3a_exact
-- name    : Airr_994VCY.OV100.five_vec_subcase3a_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:23:03.185466+00:00
-- url     : https://prove2.me/theorems/7607970d-0ba4-56d7-b9d3-4ed90bc3ce91
-- title:
--   Five vec subcase3a exact: Exact Subcase 3a rational identity (l1 = L/D in [20/11, 11/6]):
-- statement:
--   Exact Subcase 3a rational identity (l1 = L/D in [20/11, 11/6]):
--       81/44 - 2/l1 - 1/(5 - 2*l1) = (11 - 6*l1)*(27*l1 - 40) / (44*l1*(5 - 2*l1)) >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.five_vec_subcase3a_exact` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L820-L841

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.five_vec_subcase3a_exact (D L : Int) (hlo : 40 * D ≤ 27 * L) (hhi : 6 * L ≤ 11 * D) :
    81 * L * (5 * D - 2 * L) - 44 * (2 * D * (5 * D - 2 * L) + D * L) =
    (11 * D - 6 * L) * (27 * L - 40 * D) ∧
    44 * (2 * D * (5 * D - 2 * L) + D * L) ≤ 81 * L * (5 * D - 2 * L) := by sorry
