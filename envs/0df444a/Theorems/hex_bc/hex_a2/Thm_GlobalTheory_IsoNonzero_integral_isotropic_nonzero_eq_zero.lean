-- Prove2me | Theorems.hex_bc.hex_a2.Thm_GlobalTheory_IsoNonzero_integral_isotropic_nonzero_eq_zero
-- name    : GlobalTheory.IsoNonzero.integral_isotropic_nonzero_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:00:19.713267+00:00
-- url     : https://prove2.me/theorems/bca26191-81a2-5b0f-a6b0-fca0cff695f4
-- title:
--   Iso Nonzero: integral isotropic nonzero eq zero
-- statement:
--   The Iso Nonzero construction uses the integral isotropic nonzero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationInduction.lean#L25-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedEvaluationInduction.lean#L25-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_bc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMovesYByIotaAndXStatement
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationPairRelationStatement
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedEvaluationReductionStatement
import Definitions.hex_08.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseInverseFormulaStatement
import Definitions.hex_b2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseAdditiveStatement
import Definitions.hex_99.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseRationalValueStatement
import Definitions.hex_96.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseNontrivialCharacterStatement
import Definitions.hex_9a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationInduction
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.IsoNonzero
set_option maxHeartbeats 400000

theorem GlobalTheory.IsoNonzero.integral_isotropic_nonzero_eq_zero : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (M : Model σ X W) (M₁ : Model σ X W₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B W W₁ i₀ i₁ → M₁.IsGood B.ψ → ∀ (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁), IsEv B M M₁ 1 H'.ι (iso0 n H') e₀ →
    ∀ (n₁ : ℕ) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ W₁), H.IsAdapted σ B X X₁ j₀ j₁ → M₂.IsGood B.ψ → ∀ e' : Fn F n d₁ →ₗ[ℂ] Fn F n₁ d₁, IsEv B M₁ M₂ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e' → ∀ (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ Ψ ∈ schA F (Fin n × Fin d), ∀ w : Fin d₁ → E, w ≠ 0 →
      ∫ u in 𝓕, thetaSum F (e' (M₁.co.rho B.ψ (Matrix.vecMulVec (incV F H.y) (incV F w)) (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) (om (1, u.1) Ψ))))) ∂μ = 0 := by sorry
