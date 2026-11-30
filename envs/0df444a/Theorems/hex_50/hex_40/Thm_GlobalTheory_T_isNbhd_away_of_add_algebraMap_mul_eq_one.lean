-- Prove2me | Theorems.hex_50.hex_40.Thm_GlobalTheory_T_isNbhd_away_of_add_algebraMap_mul_eq_one
-- name    : GlobalTheory.T.isNbhd_away_of_add_algebraMap_mul_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:29:14.136942+00:00
-- url     : https://prove2.me/theorems/5040bf35-cbcc-49b7-bc83-8f0eebbc9b44
-- title:
--   T: is Nbhd away of add algebra Map mul eq one
-- statement:
--   The T construction uses the is Nbhd away of add algebra Map mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNbhdAwayOfAddMulEqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNbhdAwayOfAddMulEqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNbhdAwayOfAddMulEqOne
import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_19.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNbhdAwayOfAddMulEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AffineCurveNbhd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isNbhd_away_of_add_algebraMap_mul_eq_one : ∀ (B A' : Type) [CommRing B] [CommRing A'] [Algebra B A'] (f : B) (h c : A'), IsNbhd B A' f → h + algebraMap B A' f * c = 1 → IsNbhd B (Localization.Away h) f := by sorry
