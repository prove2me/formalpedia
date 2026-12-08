-- Prove2me | Theorems.hex_bd.hex_a8.Thm_GlobalTheory_ThK_KFinCoef_bounded_differentiable_foldr_lineDer
-- name    : GlobalTheory.ThK.KFinCoef.bounded_differentiable_foldr_lineDer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:42:37.367952+00:00
-- url     : https://prove2.me/theorems/bda815ca-ecf2-54c0-953c-1ea0839a371d
-- title:
--   KFin Coef: bounded differentiable foldr line Der
-- statement:
--   The KFin Coef construction uses the bounded differentiable foldr line Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFiniteFunctionsCompactBound.lean#L102-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFiniteFunctionsCompactBound.lean#L102-L133

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_4e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeAdditive
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_39.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermGrowth
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Definitions.hex_c7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteFunctionsCompactBound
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
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.KFinCoef
open GlobalTheory.SiegelSet GlobalTheory.ThK.RealLineGrowthDerivative
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ThK.KFinCoef.bounded_differentiable_foldr_lineDer : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (K : Subgroup (GAd σ J)) (S : Set (GAd σ J)), IsCompact S → (∀ k ∈ S, ∀ k' ∈ K, k * k' ∈ S) →
    ∀ (e : ℕ) (b : Fin e → GAd σ J → ℂ), (∀ j, ContinuousOn (b j) S) →
      (∀ j, ∀ k' ∈ K, ∃ c : Fin e → ℂ, ∀ k ∈ S, b j (k * k') = ∑ l, c l * b l k) →
    ∀ a : GAd σ J → ℂ, (∃ c : Fin e → ℂ, ∀ k ∈ S, a k = ∑ j, c j * b j k) →
      (∀ k ∈ S, ∀ (m : ℕ) (γ : Fin m → ℝ → GAd σ J), (∀ j, GlobalTheory.SiegelSet.IsRealLine σ J (γ j)) → (∀ j s, γ j s ∈ K) →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : Fin m → ℝ => a (k * (List.ofFn fun j => γ j (t j)).prod)) →
      ∀ l : List (ℝ → GAd σ J), (∀ ζ ∈ l, GlobalTheory.SiegelSet.IsRealLine σ J ζ ∧ ∀ s, ζ s ∈ K) →
        (∃ C : ℝ, ∀ k ∈ S, ‖l.foldr GlobalTheory.SiegelSet.lineDer a k‖ ≤ C) ∧
        ∀ ζ : ℝ → GAd σ J, GlobalTheory.SiegelSet.IsRealLine σ J ζ → (∀ s, ζ s ∈ K) → ∀ k ∈ S,
          DifferentiableAt ℝ (fun t => l.foldr GlobalTheory.SiegelSet.lineDer a (k * ζ t)) 0 := by sorry
