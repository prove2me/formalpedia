-- Prove2me | Theorems.hex_94.hex_d2.Thm_P2M_GlobalTheory_T_isExcisionNbhd_away_of_isUnit_mod__05e9a79cec0b
-- name    : P2M_GlobalTheory_T_isExcisionNbhd_away_of_isUnit_mod__05e9a79cec0b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:03.026061+00:00
-- url     : https://prove2.me/theorems/94d255d2-73e4-5a8d-8d04-909e915b5cbb
-- title:
--   P2 M Global Theory T is Excision Nbhd away of is Unit mod  05e9a79cec0b: P2 M Global Theory T is Excision Nbhd away of is Unit mod  05e9a79cec0b
-- statement:
--   The P2 M Global Theory T is Excision Nbhd away of is Unit mod  05e9a79cec0b construction uses the P2 M Global Theory T is Excision Nbhd away of is Unit mod  05e9a79cec0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdAwayOfIsUnitModStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdAwayOfIsUnitModStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ce.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayOfIsUnitMod
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayOfIsUnitModStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isExcisionNbhd_away_of_isUnit_mod__05e9a79cec0b : ∀ (B A' : Type) [CommRing B] [CommRing A'] [Algebra B A'] (f s : B), IsExcisionNbhd B A' f → IsUnit (Ideal.Quotient.mk (Ideal.span {f}) s) → IsExcisionNbhd B (Localization.Away (algebraMap B A' s)) f := by sorry

alias «GlobalTheory».«T».«isExcisionNbhd_away_of_isUnit_mod'» := P2M_GlobalTheory_T_isExcisionNbhd_away_of_isUnit_mod__05e9a79cec0b
