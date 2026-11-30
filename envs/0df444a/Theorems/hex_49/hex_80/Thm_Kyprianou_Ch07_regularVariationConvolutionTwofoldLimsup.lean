-- Prove2me | Theorems.hex_49.hex_80.Thm_Kyprianou_Ch07_regularVariationConvolutionTwofoldLimsup
-- name    : Kyprianou.Ch07.regularVariationConvolutionTwofoldLimsup
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T12:32:48.617505+00:00
-- url     : https://prove2.me/theorems/4980f406-940f-5ae0-8bdf-7164d290ffe1
-- title:
--   Twofold convolution of a regularly varying tail: upper bound
-- statement:
--   Let PiH be a measure on the real line vanishing on (-∞, 0], with 0 < PiH((1, ∞)) < ∞, whose tail function x ↦ PiH((x, ∞)) is regularly varying at infinity with index -alpha for some alpha > 0. Let nu be the normalised large-jump law of PiH. Then for every ε > 0, eventually in x the twofold convolution tail satisfies nu^{*2}((x, ∞)) / (2 nu((x, ∞))) ≤ 1 + ε.
-- source:
--   Kyprianou (2006), Fluctuations of Lévy Processes with Applications, Ch. 7 §7.4 (Lemma 7.15 proof, convolution step at n = 1); child of regularVariationConvolutionTwofold_v2.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.regularVariationConvolutionTwofoldLimsup
    (PiH : Measure Real) (alpha : Real)
    (hAlpha : 0 < alpha)
    (hPositiveJumpSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hLargeFinite : PiH (Set.Ioi (1 : Real)) < ⊤)
    (hLargePositive : 0 < PiH (Set.Ioi (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha))
    (ε : Real) (hε : 0 < ε) :
    ∀ᶠ x : Real in atTop,
      ((convolutionPower (largeJumpNormalisedLaw PiH) 2) (Set.Ioi x)).toReal /
        (((2 : Nat) : Real) * ((largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) ≤ 1 + ε := by
  sorry
