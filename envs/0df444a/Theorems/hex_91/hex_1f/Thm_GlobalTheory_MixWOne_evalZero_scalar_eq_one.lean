-- Prove2me | Theorems.hex_91.hex_1f.Thm_GlobalTheory_MixWOne_evalZero_scalar_eq_one
-- name    : GlobalTheory.MixWOne.evalZero_scalar_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:08:58.195298+00:00
-- url     : https://prove2.me/theorems/911fef30-138e-54f5-8337-c7b47ffb603a
-- title:
--   Mix WOne: eval Zero scalar eq one
-- statement:
--   The Mix WOne construction uses the eval Zero scalar eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairExtension.lean#L64-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairExtension.lean#L64-L190

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryCharacterTrivialOfSiegelStatement
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpaceStatement
import Definitions.hex_79.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitiveStatement
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionLocalFactorStatement
import Definitions.hex_68.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGlobalFactorStatement
import Definitions.hex_6e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionArchimedeanStatement
import Definitions.hex_d8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairExtension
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
open GlobalTheory GlobalTheory.MixWOne

theorem GlobalTheory.MixWOne.evalZero_scalar_eq_one : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ → ∀ e, IsEv B M M₁ 1 H'.ι (iso0 n H') e →
      ∀ c : UA σ X.J →* ℂˣ, (∀ g, ∀ Φ ∈ schA F (Fin n × Fin d), e (om (g, 1) Φ) = (c g : ℂ) • om₁ (g, 1) (e Φ)) → c = 1 := by sorry
