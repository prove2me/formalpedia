-- Prove2me | Theorems.hex_a4.hex_de.Thm_GlobalTheory_ThK_Bot_UnfFirst_holValueAt_first
-- name    : GlobalTheory.ThK.Bot.UnfFirst.holValueAt_first
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:25:44.62893+00:00
-- url     : https://prove2.me/theorems/a4dee371-d1e7-5273-9244-dbdd22c7b7e3
-- title:
--   Unf First: hol Value At first
-- statement:
--   The Unf First construction uses the hol Value At first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralDegenerateSectionHerm.lean#L97-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralDegenerateSectionHerm.lean#L97-L185

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_21.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabDefinite
import Definitions.hex_7d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemLatHatOfFinOne
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEmbeddingPreservesRationalPoints
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
import Definitions.hex_3b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryRationalEmbedding
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralDegenerateSectionHerm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.UnfFirst
open GlobalTheory.DefDoubling

theorem GlobalTheory.ThK.Bot.UnfFirst.holValueAt_first : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' → min r s' = 0 →
    ∀ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ →
    ∀ (χ : Chr F E) (s₀ : ℂ) (σ₀ : ℝ), ∀ f ∈ degPSOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ χ s₀,
    (∀ s : ℂ, σ₀ < s.re →
      GlobalTheory.AutomorphicL2Unitary.LeftInv (siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype ⊓ ratU σ X₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s) ∧
      ∀ g, GlobalTheory.Eis.CosetConv (siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype) (ratU σ X₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s) g) →
    ∀ Ψ : UA σ X₂.J → ℂ, (∀ g, GlobalTheory.Cont.HolValueAt (fun s => GlobalTheory.Eis.cosetSum (siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype) (ratU σ X₂.J)
      (flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s) g) s₀ (Ψ g)) →
    ∀ (μ : Measure (UA σ X.J)) (𝓕 : Set (UA σ X.J)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ X.J) 𝓕 μ →
      GlobalTheory.Cont.HolValueAt (fun s => ∫ g, flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s (i (g, 1)) ∂μ) s₀
        (∫ g in 𝓕, Ψ (i (g, 1)) ∂μ) := by sorry
