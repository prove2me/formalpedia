-- Prove2me | Theorems.hex_8c.hex_fe.Thm_P2M_GlobalTheory_ThK_UnipDom_Additive_mat_one__c07aa435acc2
-- name    : P2M_GlobalTheory_ThK_UnipDom_Additive_mat_one__c07aa435acc2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:10:58.900397+00:00
-- url     : https://prove2.me/theorems/8cfea5a5-16c3-5c2d-b24f-e0ce9742c405
-- title:
--   P2 M Global Theory Th K Unip Dom Additive mat one  c07aa435acc2: P2 M Global Theory Th K Unip Dom Additive mat one  c07aa435acc2
-- statement:
--   The P2 M Global Theory Th K Unip Dom Additive mat one  c07aa435acc2 construction uses the P2 M Global Theory Th K Unip Dom Additive mat one  c07aa435acc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L45-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateAdditive.lean#L45-L45

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ThK_UnipDom_Additive_mat_one__c07aa435acc2 {n : ℕ} {J : Matrix (Fin n) (Fin n) E} : mat (1 : UA σ J) = 1 := by sorry

alias «GlobalTheory».«ThK».«UnipDom».«Additive».«mat_one'» := P2M_GlobalTheory_ThK_UnipDom_Additive_mat_one__c07aa435acc2
