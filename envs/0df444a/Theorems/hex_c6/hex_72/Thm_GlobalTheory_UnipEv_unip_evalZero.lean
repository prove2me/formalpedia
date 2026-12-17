-- Prove2me | Theorems.hex_c6.hex_72.Thm_GlobalTheory_UnipEv_unip_evalZero
-- name    : GlobalTheory.UnipEv.unip_evalZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:21:48.119558+00:00
-- url     : https://prove2.me/theorems/c672fb0a-659e-5903-8a83-1001984d7f39
-- title:
--   Unip Ev: unip eval Zero
-- statement:
--   The Unip Ev construction uses the unip eval Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlaneRestriction.lean#L21-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlaneRestriction.lean#L21-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_f8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairConstantTermStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairVanishingStatement
import Definitions.hex_cf.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairEigenUniqueStatement
import Definitions.hex_3f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairSeesawStatement
import Definitions.hex_6b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairIntegralStatement
import Definitions.hex_27.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizerStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneRestriction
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
open GlobalTheory GlobalTheory.UnipEv

theorem GlobalTheory.UnipEv.unip_evalZero : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ → ∀ e, IsEv B M M₁ 1 H'.ι (iso0 n H') e →
      ∀ u ∈ unip σ W H', ∀ Φ ∈ schA F (Fin n × Fin d), e (om (1, u) Φ) = e Φ := by sorry
