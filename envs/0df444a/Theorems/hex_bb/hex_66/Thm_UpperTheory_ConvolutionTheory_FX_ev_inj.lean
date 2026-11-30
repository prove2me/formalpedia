-- Prove2me | Theorems.hex_bb.hex_66.Thm_UpperTheory_ConvolutionTheory_FX_ev_inj
-- name    : UpperTheory.ConvolutionTheory.FX.ev_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:18:50.601953+00:00
-- url     : https://prove2.me/theorems/bb667137-9321-52a2-94f6-f26371c5700a
-- title:
--   FX: ev inj
-- statement:
--   The FX construction uses the ev inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/ShiftPow.lean#L78-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/ShiftPow.lean#L78-L112

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_fd.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ShiftPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.FX.ev_inj :
    ∀ (ι : Type) [Fintype ι] (f : EP ι), (∀ Λ : ι → ℂ, ev Λ f = 0) → f = 0 := by sorry
