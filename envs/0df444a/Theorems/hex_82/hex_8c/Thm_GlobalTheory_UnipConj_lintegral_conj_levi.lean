-- Prove2me | Theorems.hex_82.hex_8c.Thm_GlobalTheory_UnipConj_lintegral_conj_levi
-- name    : GlobalTheory.UnipConj.lintegral_conj_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:06:48.863453+00:00
-- url     : https://prove2.me/theorems/828c075f-d236-58e9-99c6-da1138ed39bd
-- title:
--   Unip Conj: lintegral conj levi
-- statement:
--   The Unip Conj construction uses the lintegral conj levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjugationHaar.lean#L30-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjugationHaar.lean#L30-L168

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_54.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureFubiniLocallyCompactStatement
import Definitions.hex_cc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScalingStatement
import Definitions.hex_08.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImaginaryLineMeasureScalingStatement
import Definitions.hex_17.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentRadicalStatement
import Definitions.hex_f8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateLeviConjugationStatement
import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditiveAltBis
import Definitions.hex_9f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorphStatement
import Definitions.hex_d6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaar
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

theorem GlobalTheory.UnipConj.lintegral_conj_levi : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ (μN : Measure (unip σ G.V H)), μN.IsHaarMeasure →
    ∀ (l : (AE F E)ˣ) (g₀ : UA σ G₁.V.J) (h : UA σ G.V.J), IsLevi H l g₀ h →
    ∀ f : UA σ G.V.J → ℝ≥0∞, Measurable f →
      ∫⁻ n, f (h * n.1 * h⁻¹) ∂μN = ((absE F E l : ℝ≥0∞) ^ (b + 1))⁻¹ * ∫⁻ n, f n.1 ∂μN := by sorry
