-- Prove2me | Theorems.hex_ca.hex_71.Thm_P2M_GlobalTheory_ThK_UnipDom_PlaneMat_cA_base__c6dbd2a4e5c0
-- name    : P2M_GlobalTheory_ThK_UnipDom_PlaneMat_cA_base__c6dbd2a4e5c0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:57.367149+00:00
-- url     : https://prove2.me/theorems/ca719b53-fc77-5d74-bc3d-223efa54952c
-- title:
--   P2 M Global Theory Th K Unip Dom Plane Mat c A base  c6dbd2a4e5c0: P2 M Global Theory Th K Unip Dom Plane Mat c A base  c6dbd2a4e5c0
-- statement:
--   The P2 M Global Theory Th K Unip Dom Plane Mat c A base  c6dbd2a4e5c0 construction uses the P2 M Global Theory Th K Unip Dom Plane Mat c A base  c6dbd2a4e5c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoordParam.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoordParam.lean#L92-L94

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoordParam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.PlaneMat
open GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_UnipDom_PlaneMat_cA_base__c6dbd2a4e5c0 (σ : E →ₐ[F] E) (a : AF F) : cA σ (algebraMap (AF F) (AE F E) a) = algebraMap (AF F) (AE F E) a := by sorry

alias «GlobalTheory».«ThK».«UnipDom».«PlaneMat».«cA_base'» := P2M_GlobalTheory_ThK_UnipDom_PlaneMat_cA_base__c6dbd2a4e5c0
