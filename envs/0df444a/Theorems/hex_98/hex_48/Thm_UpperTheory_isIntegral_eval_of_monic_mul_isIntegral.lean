-- Prove2me | Theorems.hex_98.hex_48.Thm_UpperTheory_isIntegral_eval_of_monic_mul_isIntegral
-- name    : UpperTheory.isIntegral_eval_of_monic_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:01.583336+00:00
-- url     : https://prove2.me/theorems/9848103c-a2c5-5288-8f08-524b03763a24
-- title:
--   Upper Theory: is Integral eval of monic mul is Integral
-- statement:
--   The Upper Theory construction uses the is Integral eval of monic mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IsIntegralEvalOfMonicMulIsIntegral.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IsIntegralEvalOfMonicMulIsIntegral.lean#L35-L53

import Mathlib
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
import Definitions.hex_a9.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralEvalOfMonicMulIsIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ULie
open scoped TensorProduct

theorem UpperTheory.isIntegral_eval_of_monic_mul_isIntegral :
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] (P Q : Polynomial R), P.Monic → Q.Monic → (∀ u : ℂ, IsIntegral ℂ ((P * Q).eval (algebraMap ℂ R u))) → ∀ u : ℂ, IsIntegral ℂ (P.eval (algebraMap ℂ R u)) := by sorry
