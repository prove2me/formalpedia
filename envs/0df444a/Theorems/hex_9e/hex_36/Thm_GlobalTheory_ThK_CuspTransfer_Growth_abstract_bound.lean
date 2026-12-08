-- Prove2me | Theorems.hex_9e.hex_36.Thm_GlobalTheory_ThK_CuspTransfer_Growth_abstract_bound
-- name    : GlobalTheory.ThK.CuspTransfer.Growth.abstract_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:48:48.877723+00:00
-- url     : https://prove2.me/theorems/9e36bef7-19d6-5f89-a648-65a5492a72fb
-- title:
--   Growth: abstract bound
-- statement:
--   The Growth construction uses the abstract bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneIntertwiningIdentity.lean#L74-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneIntertwiningIdentity.lean#L74-L196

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
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneJacobianIdentityStatement
import Definitions.hex_9d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLineDerivativeCommutatorStatement
import Definitions.hex_dc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteFunctionsCompactBoundStatement
import Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneStabilizerActionStatement
import Definitions.hex_fe.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetLineDecompositionStatement
import Definitions.hex_34.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneIntertwiningIdentity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_dc.hex_1e.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_foldr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer GlobalTheory.ThK.CuspTransfer.Growth
open GlobalTheory.SiegelSet GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ThK.CuspTransfer.Growth.abstract_bound (h : IsCMExt F E σ) (hJ : IsHermND σ J) (P K : Subgroup (GAd σ J)) (S : Set (GAd σ J))
    (hS : ∀ k ∈ S, ∀ k' ∈ K, k * k' ∈ S) (w : P → ℝ) (U : (P → ℂ) → Prop) (A : (GAd σ J → ℂ) → Prop)
    (U1 : ∀ φ, U φ → ∃ C : ℝ, ∀ p, ‖φ p‖ ≤ C * w p)
    (U2 : ∀ φ, U φ → ∀ β, IsRealLine σ J β → ∀ hβ : ∀ s, β s ∈ P, ∃ φ', U φ' ∧ ∀ p,
      HasDerivAt (fun s => φ (p * ⟨β s, hβ s⟩)) (φ' p) 0)
    (A1 : ∀ a, A a → ∃ C : ℝ, ∀ k ∈ S, ‖a k‖ ≤ C)
    (A2 : ∀ a, A a → ∀ ζ, IsRealLine σ J ζ → (∀ s, ζ s ∈ K) → ∃ a', A a' ∧ ∀ k ∈ S,
      HasDerivAt (fun s => a (k * ζ s)) (a' k) 0)
    (hdec : ∀ γ : ℝ → GAd σ J, IsRealLine σ J γ →
      ∃ (e e' : ℕ) (β : Fin e → ℝ → GAd σ J) (ζ : Fin e' → ℝ → GAd σ J) (C : ℝ),
        (∀ j, IsRealLine σ J (β j) ∧ ∀ s, β j s ∈ P) ∧ (∀ j, IsRealLine σ J (ζ j) ∧ ∀ s, ζ j s ∈ K) ∧
        ∀ k ∈ S, ∃ (c : Fin e → ℂ) (c' : Fin e' → ℂ), (∀ j, ‖c j‖ ≤ C) ∧ (∀ j, ‖c' j‖ ≤ C) ∧
          ∀ f, IsSm σ J f → lineDer γ f =
            ∑ j, c j • lineDer (fun s => k⁻¹ * β j s * k) f + ∑ j, c' j • lineDer (ζ j) f)
    (d : ℕ) : ∀ (m : ℕ) (Φ : GAd σ J → ℂ), IsSm σ J Φ →
      (∃ (φ : Fin d → P → ℂ) (a : Fin d → GAd σ J → ℂ), (∀ i, U (φ i)) ∧ (∀ i, A (a i)) ∧
        ∀ p : P, ∀ k ∈ S, Φ (p * k) = ∑ i, φ i p * a i k) →
      ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) → l.length = m →
      ∀ lP : List (ℝ → GAd σ J), (∀ β ∈ lP, IsRealLine σ J β ∧ ∀ s, β s ∈ P) →
      ∃ C : ℝ, ∀ p : P, ∀ k ∈ S,
        ‖(lP.map fun β s => k⁻¹ * β s * k).foldr lineDer (l.foldr lineDer Φ) (p * k)‖ ≤ C * w p := by sorry
