-- Prove2me | Theorems.hex_4e.hex_81.Thm_GlobalTheory_ThK_UnipDom_PlaneRatC_incM_gam_mulVec
-- name    : GlobalTheory.ThK.UnipDom.PlaneRatC.incM_gam_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:23.732363+00:00
-- url     : https://prove2.me/theorems/4e81188b-a4e5-563f-b000-606d6667f783
-- title:
--   Plane Rat C: inc M gam mul Vec
-- statement:
--   The Plane Rat C construction uses the inc M gam mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalCentralUnipotentExists.lean#L154-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalCentralUnipotentExists.lean#L154-L167

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_64.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentExists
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.PlaneRatC
open GlobalTheory.ThK.UnipDom.Additive
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnipDom.PlaneRatC.incM_gam_mulVec (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x : Fin n → E) (c : E)
    (v : Fin n → AE F E) :
    incM F (gam σ J x c) *ᵥ v = v - (inclR (F := F) (AF F) c * fA σ J v (incV F x)) • incV F x := by sorry
