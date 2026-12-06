-- Prove2me | Theorems.hex_76.hex_45.Thm_GlobalTheory_ThK_LiftConst_thLift_def
-- name    : GlobalTheory.ThK.LiftConst.thLift_def
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:38:08.717623+00:00
-- url     : https://prove2.me/theorems/7645bcf6-27d3-5427-ba9f-6bd37c2b07d8
-- title:
--   Lift Const: th Lift def
-- statement:
--   The Lift Const construction uses the th Lift def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftDef.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftDef.lean#L19-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftConst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LiftConst.thLift_def {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (Φ : (Fin n × Fin d → AF F) → ℂ)
    (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J)) (f : UA σ W.J → ℂ) (g : UA σ X.J) :
    thLift om Φ μ 𝓕 f g = ∫ h in 𝓕, f h * (starRingEnd ℂ) (theta om Φ g h) ∂μ := by sorry
