-- Prove2me | Theorems.hex_cc.hex_42.Thm_GlobalTheory_T_matched_theta_integral_rational_invariant
-- name    : GlobalTheory.T.matched_theta_integral_rational_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:40:56.741608+00:00
-- url     : https://prove2.me/theorems/cc42c2c6-2a5f-5fac-81b0-955647af2deb
-- title:
--   T: matched theta integral rational invariant
-- statement:
--   The T construction uses the matched theta integral rational invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaIntegralRationalInvariantStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaIntegralRationalInvariantStatement.lean#L11-L15

import Mathlib
import Definitions.hex_99.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariantStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matched_theta_integral_rational_invariant : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
    ∀ Φ₁' ∈ G.M'.So B.ψ B.τ₁, ∀ (μ : Measure (UA σ G.W.J)) (𝓕 : Set (UA σ G.W.J)) (f : UA σ G.W.J → ℂ),
      ∀ γ ∈ ratU σ G.V'.J, ∀ g, thLift om' Φ₁' μ 𝓕 f (γ * g) = thLift om' Φ₁' μ 𝓕 f g := by sorry
