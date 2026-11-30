-- Prove2me | Theorems.hex_b8.hex_49.Thm_UpperTheory_ConvolutionTheory_FX_esymm_pow
-- name    : UpperTheory.ConvolutionTheory.FX.esymm_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:46.289991+00:00
-- url     : https://prove2.me/theorems/b849371d-60e8-4bb9-bc9b-883c7ef7d3f9
-- title:
--   FX: esymm pow
-- statement:
--   The FX construction uses the esymm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/PowSym.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/PowSym.lean#L5-L25

import Mathlib
import Definitions.hex_9f.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PowSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.esymm_pow :
    ∀ (n f : ℕ) (i : Fin n), ∃ g : MvPolynomial (Fin n) ℂ, aeval (fun j : Fin n => esymm (Fin n) ℂ (j + 1)) g = aeval (fun r : Fin n => (X r : MvPolynomial (Fin n) ℂ) ^ f) (esymm (Fin n) ℂ (i + 1)) := by sorry
