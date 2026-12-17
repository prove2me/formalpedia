-- Prove2me | Theorems.hex_74.hex_13.Thm_GlobalTheory_MixWP_evalZero_levi_unitary
-- name    : GlobalTheory.MixWP.evalZero_levi_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:10:16.521984+00:00
-- url     : https://prove2.me/theorems/74130854-2de3-5ed7-9f53-0e9e16513681
-- title:
--   Mix WP: eval Zero levi unitary
-- statement:
--   The Mix WP construction uses the eval Zero levi unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlaneLocalFactor.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlaneLocalFactor.lean#L18-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairDualStatement
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairEigenStatement
import Definitions.hex_17.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConstantStatement
import Definitions.hex_7f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneLocalFactor
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.MixWP

theorem GlobalTheory.MixWP.evalZero_levi_unitary : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ → ∀ e, IsEv B M M₁ 1 H'.ι (iso0 n H') e →
      ∀ h₁ m, IsLevi H' 1 h₁ m → ∀ Φ ∈ schA F (Fin n × Fin d), e (om (1, m) Φ) = om₁ (1, h₁) (e Φ) := by sorry
