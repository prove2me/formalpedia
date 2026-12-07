-- Prove2me | Theorems.hex_7f.hex_68.Thm_GlobalTheory_ThK_UnipDom_PlaneMat_mul_incM_apply
-- name    : GlobalTheory.ThK.UnipDom.PlaneMat.mul_incM_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:02.463387+00:00
-- url     : https://prove2.me/theorems/7f68e131-51d7-5126-be5e-1b389b93e78d
-- title:
--   Plane Mat: mul inc M apply
-- statement:
--   The Plane Mat construction uses the mul inc M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoordParam.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoordParam.lean#L60-L62

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoordParam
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

theorem GlobalTheory.ThK.UnipDom.PlaneMat.mul_incM_apply {n : ℕ} {κ : Type} (M : Matrix (Fin n) (Fin n) (AE F E)) (P : Matrix (Fin n) κ E)
    (i : Fin n) (o : κ) : (M * incM F P) i o = (M *ᵥ incV F (fun k => P k o)) i := by sorry
