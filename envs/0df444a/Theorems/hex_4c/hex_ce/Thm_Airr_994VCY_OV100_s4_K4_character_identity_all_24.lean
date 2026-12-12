-- Prove2me | Theorems.hex_4c.hex_ce.Thm_Airr_994VCY_OV100_s4_K4_character_identity_all_24
-- name    : Airr_994VCY.OV100.s4_K4_character_identity_all_24
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:21:10.895934+00:00
-- url     : https://prove2.me/theorems/4cce7f7b-96db-5549-a00a-830119ac37c1
-- title:
--   S4 K4 character identity all 24: Exact S_4 character splitting verified across ALL 24 permutations of S_4:
-- statement:
--   Exact S_4 character splitting verified across ALL 24 permutations of S_4:
--       chi_{(2,2)}(p) - chi_{(2,1,1)}(p) + chi_{(1^4)}(p) = 2*psiPairs(p) - 2*chi_{(2,1,1)}(p).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.s4_K4_character_identity_all_24` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L138-L143

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.s4_K4_character_identity_all_24 :
    perms4.map (fun p => chi22 p - chi211 p + chi1111 p) =
    perms4.map (fun p => 2 * psiPairs p - 2 * chi211 p) := by sorry
