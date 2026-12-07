-- Prove2me | Theorems.hex_65.hex_3f.Thm_GlobalTheory_ThKExpandXNz_injective_real_frequencies
-- name    : GlobalTheory.ThKExpandXNz.injective_real_frequencies
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:29:52.104148+00:00
-- url     : https://prove2.me/theorems/653f034c-aacf-5294-8069-6e0e4a1c62e9
-- title:
--   Th KExpand XNz: injective real frequencies
-- statement:
--   The Th KExpand XNz construction uses the injective real frequencies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelVanishing.lean#L49-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedMixedModelVanishing.lean#L49-L115

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelEvaluationStatement
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_66.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishingStatement
import Definitions.hex_4f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaEmbeddingExists
import Definitions.hex_83.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaSumsTranslatesVanishStatement
import Definitions.hex_0f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedMixedModelVanishing
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_RealFreq_injective_real_frequencies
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
open GlobalTheory GlobalTheory.ThKExpandXNz
open GlobalTheory.RealFreq Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKExpandXNz.injective_real_frequencies (σ : E →ₐ[F] E) (B : Base F E)
    {n n₁ d : ℕ} (X : Spc F E n) (X₁ : Spc F E n₁) (W : Spc F E d) (M : Model σ X W) (H : Plane E n n₁) (j₀ j₁ : ℕ)
    (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hB : B.IsGood σ) (hsig : ∃ r s r' s' : ℕ, X.IsHerm σ B r s ∧ W.IsSkew σ B r' s') :
    ∃ (N : ℕ) (emb : (Fin N → ℝ) → (Fin d → AE F E)) (lam : (Fin d → E) → Fin N → ℝ), Function.Injective lam ∧
      ∀ (w : Fin d → E) (t : Fin N → ℝ),
        B.ψ ((M.co.e (Matrix.vecMulVec (incV F H.y) (incV F w))).1 ⬝ᵥ (M.co.e (Matrix.vecMulVec (incV F H.x) (emb t))).2 -
          (M.co.e (Matrix.vecMulVec (incV F H.x) (emb t))).1 ⬝ᵥ (M.co.e (Matrix.vecMulVec (incV F H.y) (incV F w))).2) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ j, (lam w j : ℂ) * (t j : ℂ)) := by sorry
