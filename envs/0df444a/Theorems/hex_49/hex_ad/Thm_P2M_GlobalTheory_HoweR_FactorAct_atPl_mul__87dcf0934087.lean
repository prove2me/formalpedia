-- Prove2me | Theorems.hex_49.hex_ad.Thm_P2M_GlobalTheory_HoweR_FactorAct_atPl_mul__87dcf0934087
-- name    : P2M_GlobalTheory_HoweR_FactorAct_atPl_mul__87dcf0934087
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:07:13.417206+00:00
-- url     : https://prove2.me/theorems/49adc5b7-95bb-58b7-b637-62850128a565
-- title:
--   P2 M Global Theory Howe R Factor Act at Pl mul  87dcf0934087: P2 M Global Theory Howe R Factor Act at Pl mul  87dcf0934087
-- statement:
--   The P2 M Global Theory Howe R Factor Act at Pl mul  87dcf0934087 construction uses the P2 M Global Theory Howe R Factor Act at Pl mul  87dcf0934087 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodGlRepPiTensorActionAtFactorAndCommute.lean#L23-L25

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodGlRepPiTensorActionAtFactorAndCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.FactorAct
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

theorem P2M_GlobalTheory_HoweR_FactorAct_atPl_mul__87dcf0934087 (w : T) (L L' : Module.End ℂ (V w)) : atPl w (L * L') = atPl w L * atPl w L' := by sorry

alias «GlobalTheory».«HoweR».«FactorAct».«atPl_mul'» := P2M_GlobalTheory_HoweR_FactorAct_atPl_mul__87dcf0934087
