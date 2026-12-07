-- Prove2me | Theorems.hex_d7.hex_09.Thm_GlobalTheory_UnipChart_inv_uElt
-- name    : GlobalTheory.UnipChart.inv_uElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:18:13.989511+00:00
-- url     : https://prove2.me/theorems/d7091378-68a9-5351-a944-f33beb2bdbca
-- title:
--   Unip Chart: inv u Elt
-- statement:
--   The Unip Chart construction uses the inv u Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalCoordinateHomeomorph.lean#L280-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalCoordinateHomeomorph.lean#L280-L281

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_3a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHyperbolicPlaneRestrictedForm
import Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipChart
open GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.MatEq GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d b : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}

theorem GlobalTheory.UnipChart.inv_uElt (h : Hyp σ J J₁ H) (β : Fin b → AE F E) (c : AE F E) (hc : c + cA σ c = -fA σ J₁ β β) :
    Units.val ((uElt h β c hc).1⁻¹) = uMat σ J H (-β) (cA σ c) := by sorry
