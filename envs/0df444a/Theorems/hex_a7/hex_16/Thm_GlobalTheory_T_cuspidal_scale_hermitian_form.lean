-- Prove2me | Theorems.hex_a7.hex_16.Thm_GlobalTheory_T_cuspidal_scale_hermitian_form
-- name    : GlobalTheory.T.cuspidal_scale_hermitian_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:22.3832+00:00
-- url     : https://prove2.me/theorems/a716730e-651f-59bf-a9ca-75b5719ded64
-- title:
--   T: cuspidal scale hermitian form
-- statement:
--   The T construction uses the cuspidal scale hermitian form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalScaleHermitianFormStatement.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalScaleHermitianFormStatement.lean#L15-L19

import Mathlib
import Definitions.hex_22.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalScaleHermitianForm
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_bb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalScaleHermitianFormStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidal_scale_hermitian_form : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J₀ J₁ : Matrix (Fin n) (Fin n) E) (k : E), k ≠ 0 → J₁ = k • J₀ →
    ∀ (φ₀ : GAd σ J₀ → ℂ) (φ₁ : GAd σ J₁ → ℂ), (∀ (g : GAd σ J₀) (g' : GAd σ J₁), g.1 = g'.1 → φ₁ g' = φ₀ g) →
      IsCuspidal σ J₀ φ₀ → IsCuspidal σ J₁ φ₁ := by sorry
