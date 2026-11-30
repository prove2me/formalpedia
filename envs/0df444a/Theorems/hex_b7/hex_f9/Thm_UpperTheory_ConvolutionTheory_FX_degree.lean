-- Prove2me | Theorems.hex_b7.hex_f9.Thm_UpperTheory_ConvolutionTheory_FX_degree
-- name    : UpperTheory.ConvolutionTheory.FX.degree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:39.938408+00:00
-- url     : https://prove2.me/theorems/b7f9f834-d7f1-5f48-9189-de7d9b46bc9e
-- title:
--   FX: degree
-- statement:
--   The FX construction uses the degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Degree.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/Degree.lean#L28-L54

import Mathlib
import Definitions.hex_25.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Degree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.degree :
    ∃ d : ℕ → ℕ, Tendsto (fun j : ℕ => (d j : ℝ) / j) atTop (𝓝 0) ∧ ∀ B : ℝ, ∀ᶠ j : ℕ in atTop, Real.exp (B * j) ≤ (d j).factorial := by sorry
