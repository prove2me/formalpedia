-- Prove2me | Theorems.hex_86.hex_ac.Thm_GlobalTheory_FoldLine_lintegral_fd_le_iwasawa
-- name    : GlobalTheory.FoldLine.lintegral_fd_le_iwasawa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T07:11:06.748121+00:00
-- url     : https://prove2.me/theorems/86ac8ea7-1292-5176-a443-9bc99cd8b7db
-- title:
--   Fold Line: lintegral fd le iwasawa
-- statement:
--   The Fold Line construction uses the lintegral fd le iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarFundamentalDomainParabolicIntegral.lean#L76-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarFundamentalDomainParabolicIntegral.lean#L76-L141

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_9d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedNonzero
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_b5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviHaarStabilizerMeasureStatement
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegralStatement
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPointsStatement
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBisStatement
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviRationalPointVectorActionStatement
import Definitions.hex_b5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarLeviDecompositionStatement
import Definitions.hex_9f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomainAltBis
import Definitions.hex_73.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundamentalDomainParabolicIntegral
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open GlobalTheory GlobalTheory.FoldLine

theorem GlobalTheory.FoldLine.lintegral_fd_le_iwasawa : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → (reS X Y).IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ (μX : Measure (UA σ X.J)) (μ₁ : Measure (UA σ X₁.J)) (D₁ : Set (UA σ X₁.J)), μX.IsHaarMeasure → μ₁.IsHaarMeasure → IsFundamentalDomain (ratU σ X₁.J) D₁ μ₁ → ∀ (K : Subgroup (UA σ X.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab (X := X) B K → μK.IsHaarMeasure → μ.IsHaarMeasure → ∀ m : (AE F E)ˣ → UA σ X₁.J → UA σ X.J, (∀ l g₀, IsLevi (W₁ := X₁) H l g₀ (m l g₀)) → ∀ Q : Subgroup (UA σ X.J), (∀ q, q ∈ Q ↔ q ∈ ratU σ X.J ∧ mat q *ᵥ incV F H.x = incV F H.x) → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ 𝓓 : Set (UA σ X.J), IsFundamentalDomain Q 𝓓 μX → ∀ f : UA σ X.J → ℝ≥0∞, AEMeasurable f μX → (∀ q ∈ Q, ∀ g, f (q * g) = f g) → (∀ u ∈ unip σ X H, ∀ g, f (u * g) = f g) → ∫⁻ g in 𝓓, f g ∂μX ≤ C * ∫⁻ k, ∫⁻ l, ∫⁻ g₀ in D₁, f (m l g₀ * k.1) * ENNReal.ofReal ((absE F E l : ℝ) ^ (1 - (n : ℝ))) ∂μ₁ ∂μ ∂μK := by sorry
