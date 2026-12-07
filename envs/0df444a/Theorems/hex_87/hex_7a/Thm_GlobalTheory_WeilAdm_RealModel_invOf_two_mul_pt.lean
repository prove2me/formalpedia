-- Prove2me | Theorems.hex_87.hex_7a.Thm_GlobalTheory_WeilAdm_RealModel_invOf_two_mul_pt
-- name    : GlobalTheory.WeilAdm.RealModel.invOf_two_mul_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:21:31.537289+00:00
-- url     : https://prove2.me/theorems/877abe98-a004-59f9-9184-be43c6b6c850
-- title:
--   Real Model: inv Of two mul pt
-- statement:
--   The Real Model construction uses the inv Of two mul pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearModelArchimedeanSchroedingerStandard.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearModelArchimedeanSchroedingerStandard.lean#L39-L53

import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_fc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearModelArchimedeanSchroedingerStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped RealInnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.WeilAdm GlobalTheory.WeilAdm.RealModel
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.WeilAdm.RealModel.invOf_two_mul_pt (S : mixedEmbedding.mixedSpace F) :
    ∃ t, ⅟(2 : AdeleRing (𝓞 F) F) * pt S = pt t ∧ t + t = S := by sorry
