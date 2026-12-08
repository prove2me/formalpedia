-- Prove2me | Theorems.hex_6e.hex_86.Thm_GlobalTheory_ThK_CuspTransfer_Growth_datum_deriv
-- name    : GlobalTheory.ThK.CuspTransfer.Growth.datum_deriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:50:28.180781+00:00
-- url     : https://prove2.me/theorems/6e86f06b-cb65-5d00-934c-ba7e0cc936f6
-- title:
--   Growth: datum deriv
-- statement:
--   The Growth construction uses the datum deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneIntertwiningIdentity.lean#L198-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneIntertwiningIdentity.lean#L198-L238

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_dc.hex_1e.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_foldr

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

theorem GlobalTheory.ThK.CuspTransfer.Growth.datum_deriv (h : IsCMExt F E σ) {n₁ : ℕ} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {P : Subgroup (GAd σ J)}
    (π : P →* GAd σ J₁) (hπ : Continuous π) (hπi : ∀ p : P, p.1 ∈ infPts σ J → π p ∈ infPts σ J₁)
    (η : P → ℂ) (hη : Continuous η) (hη1 : η 1 = 1) (hηm : ∀ p q, η (p * q) = η p * η q) (w : GAd σ J₁ → ℝ)
    {f : GAd σ J₁ → ℂ} (hf : IsSm σ J₁ f)
    (hg : ∀ l : List (ℝ → GAd σ J₁), (∀ γ ∈ l, IsRealLine σ J₁ γ) → ∃ C : ℝ, ∀ y, ‖l.foldr lineDer f y‖ ≤ C * w y)
    {β : ℝ → GAd σ J} (hβ : IsRealLine σ J β) (hP : ∀ s, β s ∈ P) :
    ∃ f' : GAd σ J₁ → ℂ, IsSm σ J₁ f' ∧
      (∀ l : List (ℝ → GAd σ J₁), (∀ γ ∈ l, IsRealLine σ J₁ γ) → ∃ C : ℝ, ∀ y, ‖l.foldr lineDer f' y‖ ≤ C * w y) ∧
      ∀ p : P, HasDerivAt (fun s => η (p * ⟨β s, hP s⟩) * f (π (p * ⟨β s, hP s⟩))) (η p * f' (π p)) 0 := by sorry
