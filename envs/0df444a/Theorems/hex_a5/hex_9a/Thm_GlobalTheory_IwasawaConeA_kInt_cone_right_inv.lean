-- Prove2me | Theorems.hex_a5.hex_9a.Thm_GlobalTheory_IwasawaConeA_kInt_cone_right_inv
-- name    : GlobalTheory.IwasawaConeA.kInt_cone_right_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:33:58.270341+00:00
-- url     : https://prove2.me/theorems/a59a5463-7970-50a9-ab05-0ef7b9017d32
-- title:
--   Iwasawa Cone A: k Int cone right inv
-- statement:
--   The Iwasawa Cone A construction uses the k Int cone right inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizerBis.lean#L14-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizerBis.lean#L14-L105

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerArchimedeanIntegralUnfoldStatement
import Definitions.hex_91.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanEigenvectorIdeleMemStatement
import Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecompositionStatement
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementCompositionRuleStatement
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentProductDecompositionStatement
import Definitions.hex_9b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalAltBis
import Definitions.hex_3b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizerBis
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.IwasawaConeA.kInt_cone_right_inv : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K → ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))),
    μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ m : (AE F E)ˣ → UA σ G.V.J, (∀ l ∈ idelesAt E (evI F), IsLevi (W₁ := G₁.V) H l 1 (m l) ∧ m l ∈ UAt σ G.V (evI F)) →
    ∀ L : UA σ G.V.J → ℂ, ContinuousOn L (UAt σ G.V (evI F)) →
    (∀ n ∈ unip σ G.V H, n ∈ UAt σ G.V (evI F) → ∀ x ∈ UAt σ G.V (evI F), L (n * x) = L x) →
    (∀ (g₀ : UA σ G₁.V.J) (g' : UA σ G.V.J), IsLevi H 1 g₀ g' → g' ∈ UAt σ G.V (evI F) → g₀ ∈ UAt σ G₁.V (evI F) →
      ∀ x ∈ UAt σ G.V (evI F), L (g' * x) = L x) →
    (∀ g ∈ UAt σ G.V (evI F), Integrable (fun p : KAt K (evI F) × idelesAt E (evI F) =>
      L (m p.2.1⁻¹ * p.1.1 * g) * (((absE F E p.2.1 : ℝ) ^ ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ)) (μK.prod μ)) →
    ∀ g ∈ UAt σ G.V (evI F),
      ∫ k, ∫ l, L (m l.1⁻¹ * k.1 * g) * (((absE F E l.1 : ℝ) ^ ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ) ∂μ ∂μK =
        ∫ k, ∫ l, L (m l.1⁻¹ * k.1) * (((absE F E l.1 : ℝ) ^ ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ) ∂μ ∂μK := by sorry
