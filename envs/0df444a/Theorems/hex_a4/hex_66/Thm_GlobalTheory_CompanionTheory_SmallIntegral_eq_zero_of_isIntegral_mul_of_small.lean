-- Prove2me | Theorems.hex_a4.hex_66.Thm_GlobalTheory_CompanionTheory_SmallIntegral_eq_zero_of_isIntegral_mul_of_small
-- name    : GlobalTheory.CompanionTheory.SmallIntegral.eq_zero_of_isIntegral_mul_of_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:05:51.57714+00:00
-- url     : https://prove2.me/theorems/a466412a-887a-5559-9b14-9f7d3655dc12
-- title:
--   Small Integral: eq zero of is Integral mul of small
-- statement:
--   The Small Integral construction uses the eq zero of is Integral mul of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfIsIntegralMulOfSmall.lean#L8-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfIsIntegralMulOfSmall.lean#L8-L47

import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_a6.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfIsIntegralMulOfSmall
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallIntegral

theorem GlobalTheory.CompanionTheory.SmallIntegral.eq_zero_of_isIntegral_mul_of_small :
    ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (y : E), 0 < d →
      IsIntegral ℤ ((d : E) * y) → ∀ ε : ℝ, (∀ φ : E →+* ℂ, ‖φ y‖ ≤ ε) →
      ((d : ℝ) * ε) ^ Module.finrank ℚ E < 1 → y = 0 := by sorry
