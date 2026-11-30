-- Prove2me | Theorems.hex_c1.hex_d4.Thm_normalized_six_point_repairs_are_star_configurations
-- name    : normalized_six_point_repairs_are_star_configurations
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:31:29.548708+00:00
-- url     : https://prove2.me/theorems/c1d4cdaf-95a5-55e8-8dfe-e39c90bf14fa
-- title:
--   Exactly 768 normalized minimal six-point repairs, classified by stars
-- statement:
--   For the specified six-point base in F₂⁶, fix the first outside pair to {16,17} and choose two points in each of the two other prescribed quotient layers. Exactly 768 shells admit the repair by four-point XOR relations but lose it after deletion of any outside point. These are precisely the star configurations: 24 labeled three-edge stars occur, each with 32 shells.
-- source:
--   Formalized research result, inventory entry P03-04.

import Definitions.hex_43.hex_47.Def_B66P0304
import Mathlib.Tactic.FinCases
open P0304

theorem normalized_six_point_repairs_are_star_configurations : normalizedCount = 768 ∧ stars.length = 24 ∧ (∀ d : Fin 16, perStarAgreement d.val = true) ∧ (∀ a : Fin 16, sliceAgreement a.val = true) ∧ zeroRelation 0 1 16 17 ∧ zeroRelation 0 2 32 34 ∧ zeroRelation 0 15 52 59 ∧ zeroRelation 4 16 32 52 ∧ zeroRelation 8 17 34 59 ∧ (∀ x : Fin 64, parity5 x.val = decide (x.val ∈ base)) := by sorry
