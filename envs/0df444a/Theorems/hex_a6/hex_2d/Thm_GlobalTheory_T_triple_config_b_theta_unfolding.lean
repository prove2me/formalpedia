-- Prove2me | Theorems.hex_a6.hex_2d.Thm_GlobalTheory_T_triple_config_b_theta_unfolding
-- name    : GlobalTheory.T.triple_config_b_theta_unfolding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T23:05:12.210235+00:00
-- url     : https://prove2.me/theorems/a62dbab8-30f2-5093-883e-3ea38c434c49
-- title:
--   T: triple config b theta unfolding
-- statement:
--   The T construction uses the triple config b theta unfolding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleConfigBThetaUnfoldingStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleConfigBThetaUnfoldingStatement.lean#L12-L13

import Mathlib
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleConfigBThetaUnfolding
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleConfigBThetaUnfoldingStatement
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ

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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triple_config_b_theta_unfolding : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)) (hC : CfgB B G G₁ H H') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (hT : IsTriple B G X om om') (hT₁ : IsTriple B G₁ X om₁ om₁') (V₂ : Spc F E a) (n₁ : ℕ) (X₁ : Spc F E n₁) (H₀ : Plane E a n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ G₁.W) (e₂ : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F n₁ (a + b)) (hV₂ : (reS G.V V₂).IsHerm σ B (a - G.p) G.p) (hH₀ : H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁) (hM₂ : M₂.IsGood B.ψ) (hev : IsEv B G.M M₂ H₀.ι H'.ι (isoA H₀ H') e₂) (Φ : Fn F a (a + (b + 2))) (hΦ : Φ ∈ PolData B G.M) (h : UA σ G.W.J) (Q : Subgroup (UA σ G.V.J)) (hQ : ∀ q, q ∈ Q ↔ q ∈ ratU σ G.V.J ∧ mat q *ᵥ incV F H₀.x = incV F H₀.x), ∃ S : Set (UA σ G.V.J), (∀ g : UA σ G.V.J, ∃ q ∈ Q, q * g ∈ S) ∧ ∫⁻ g in S, ‖thetaSum F (e₂ (G.M.co.rho B.ψ (shiftA H₀ H' 1) (om (g, h) Φ)))‖ₑ ∂G.M.μ < ⊤ := by sorry
