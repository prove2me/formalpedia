-- Prove2me | Theorems.hex_62.hex_fe.Thm_UpperTheory_ConvolutionTheory_FX_separate_points
-- name    : UpperTheory.ConvolutionTheory.FX.separate_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:48.548489+00:00
-- url     : https://prove2.me/theorems/62fe92f4-d23f-4c8d-a995-9611706ff34d
-- title:
--   FX: separate points
-- statement:
--   The FX construction uses the separate points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Points.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Points.lean#L5-L19

import Mathlib
import Definitions.hex_97.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Points
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.separate_points :
    ∀ (σ B : Type) [Fintype B] (x : σ → ℂ) (y : B → σ → ℂ), (∀ s, y s ≠ x) → ∃ p : MvPolynomial σ ℂ, eval x p = 1 ∧ ∀ s, eval (y s) p = 0 := by sorry
