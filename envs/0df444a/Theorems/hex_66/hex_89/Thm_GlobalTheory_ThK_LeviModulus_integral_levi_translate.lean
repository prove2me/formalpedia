-- Prove2me | Theorems.hex_66.hex_89.Thm_GlobalTheory_ThK_LeviModulus_integral_levi_translate
-- name    : GlobalTheory.ThK.LeviModulus.integral_levi_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:24.017577+00:00
-- url     : https://prove2.me/theorems/66898fab-ea61-596f-a35c-99eaf1dd01b8
-- title:
--   Levi Modulus: integral levi translate
-- statement:
--   The Levi Modulus construction uses the integral levi translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleRestrictionHermitianAdaptedPlane.lean#L24-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleRestrictionHermitianAdaptedPlane.lean#L24-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_52.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConstStatement
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegralStatement
import Definitions.hex_3f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureConjugationInvariantStatement
import Definitions.hex_38.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentClosedFundamentalDomainStatement
import Definitions.hex_42.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarLeviConjMeasureStatement
import Definitions.hex_5f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentAltBis
import Definitions.hex_27.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRationalStatement
import Definitions.hex_50.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainTranslateStatement
import Definitions.hex_f8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleRestrictionHermitianAdaptedPlane
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LeviModulus

theorem GlobalTheory.ThK.LeviModulus.integral_levi_translate : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (V₂ : Spc F E a) (n₁ : ℕ) (X₁ : Spc F E n₁) (H₀ : Plane E a n₁) (j₀ j₁ d₂ : ℕ) (W₂ : Spc F E d₂) (M₂ : Model σ X₁ W₂), (reS G.V V₂).IsHerm σ B (a - G.p) G.p → H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁ → M₂.IsGood B.ψ → ∀ (t : (AE F E)ˣ) (m₀ : UA σ G.V.J), IsLevi (W₁ := X₁) H₀ (Units.map (cA σ : AE F E →* AE F E) t) 1 m₀ → ∀ 𝓓 : Set (UA σ G.V.J), IsFundamentalDomain ↥(ratU σ G.V.J ⊓ Subgroup.closure {g : UA σ G.V.J | mat g *ᵥ incV F H₀.x = incV F H₀.x}) 𝓓 G.M.μ → ∀ φ : UA σ G.V.J → ENNReal, AEMeasurable φ G.M.μ → (∀ q ∈ ratU σ G.V.J ⊓ Subgroup.closure {g : UA σ G.V.J | mat g *ᵥ incV F H₀.x = incV F H₀.x}, ∀ g, φ (q * g) = φ g) → (∀ n ∈ unip σ G.V H₀, ∀ g, φ (n * g) = φ g) → ENNReal.ofReal ((absE F E t : ℝ) ^ ((a : ℝ) - 1)) * ∫⁻ g in 𝓓, φ (m₀⁻¹ * g) ∂G.M.μ = ∫⁻ g in 𝓓, φ g ∂G.M.μ := by sorry
