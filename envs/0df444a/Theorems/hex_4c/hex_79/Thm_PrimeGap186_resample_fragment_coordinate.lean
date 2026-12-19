-- Prove2me | Theorems.hex_4c.hex_79.Thm_PrimeGap186_resample_fragment_coordinate
-- name    : PrimeGap186.resample_fragment_coordinate
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:45:45.677436+00:00
-- url     : https://prove2.me/theorems/4c79015c-f105-53f3-994a-fcfce5d1656e
-- title:
--   Resampling one coordinate of an infinite product of fragment laws
-- statement:
--   An independent fresh draw replacing one coordinate in a doubly infinite product of arbitrary fragment probability laws leaves all nonnegative measurable test integrals unchanged.
-- source:
--   Independent dyadic band step of the prime gap 186 mission. https://prove2.me/theorems/bae42cd4-8343-568b-a38d-c3a31f908ef5 . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal
open Set

namespace PrimeGap186

theorem resample_fragment_coordinate (P : ℤ → Measure (FiniteMeasure ℝ)) [∀ i, IsProbabilityMeasure (P i)]
    (j : ℤ) (f : (ℤ → FiniteMeasure ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.infinitePi P) =
      ∫⁻ ω, ∫⁻ a, f (Function.update ω j a) ∂P j ∂Measure.infinitePi P := by sorry

end PrimeGap186
