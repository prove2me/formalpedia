-- Prove2me | Theorems.hex_88.hex_06.Thm_UpperTheory_ConvolutionTheory_FX_sub_eq_zero_iff
-- name    : UpperTheory.ConvolutionTheory.FX.sub_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:34:11.435275+00:00
-- url     : https://prove2.me/theorems/880641f2-ff42-52da-b9d1-437b14dda197
-- title:
--   FX: sub eq zero iff
-- statement:
--   The FX construction uses the sub eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/SubEqZeroIff.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/SubEqZeroIff.lean#L8-L20

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_fd.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ShiftPow
import Definitions.hex_97.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingleAlt
import Definitions.hex_f1.hex_66.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SubEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.sub_eq_zero_iff :
    ∀ (ι κ : Type) [Fintype ι] (b : Fam ι κ) (F : KF ι κ), b.sub F = 0 ↔ ∀ Λ h, b.Mem Λ h → evK Λ h F = 0 := by sorry
