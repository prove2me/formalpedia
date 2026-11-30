-- Prove2me | Theorems.hex_ad.hex_4a.Thm_GlobalTheory_CuspRep_JointCont_unip_mul_eq
-- name    : GlobalTheory.CuspRep.JointCont.unip_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:07:25.563474+00:00
-- url     : https://prove2.me/theorems/ad4ad178-d276-5851-9f59-a796bf9d3b2c
-- title:
--   Joint Cont: unip mul eq
-- statement:
--   The Joint Cont construction uses the unip mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartUnipotentFderivContinuousOn.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartUnipotentFderivContinuousOn.lean#L53-L56

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.CuspRep.JointCont.unip_mul_eq (g : GA E a) (x : BlockIx a r → Ad E) :
    unip x * g = finGL E a (finPart g x) * infGL E a (infPart g x) := by sorry
