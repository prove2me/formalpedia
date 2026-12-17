-- Prove2me | Theorems.hex_a9.hex_61.Thm_GlobalTheory_ThK_LiftConstLeft_thLift_rat_left
-- name    : GlobalTheory.ThK.LiftConstLeft.thLift_rat_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:43:34.946134+00:00
-- url     : https://prove2.me/theorems/a961761d-3fd1-59f5-a7e7-235f91996c92
-- title:
--   Lift Const Left: th Lift rat left
-- statement:
--   The Lift Const Left construction uses the th Lift rat left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaIntegralRationalInvariant.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaIntegralRationalInvariant.lean#L15-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumInvariantRationalUnitaryStatement
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_99.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariant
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftConstLeft

theorem GlobalTheory.ThK.LiftConstLeft.thLift_rat_left : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
    ∀ Φ₁' ∈ G.M'.So B.ψ B.τ₁, ∀ (μ : Measure (UA σ G.W.J)) (𝓕 : Set (UA σ G.W.J)) (f : UA σ G.W.J → ℂ),
      ∀ γ ∈ ratU σ G.V'.J, ∀ g, thLift om' Φ₁' μ 𝓕 f (γ * g) = thLift om' Φ₁' μ 𝓕 f g := by sorry
