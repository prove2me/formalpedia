-- Prove2me | Theorems.hex_91.hex_b0.Thm_PrimeGap186_size_bias_to_renewal
-- name    : PrimeGap186.size_bias_to_renewal
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:08:39.121158+00:00
-- url     : https://prove2.me/theorems/91b06ef3-2e47-516d-8845-1c27f7f11a75
-- title:
--   Integrated renewal from a truncated size-bias identity for a finite measure
-- statement:
--   Let T be a nonnegative measurable variable on a finite measure space. Suppose the integral of T on the event $T<x$ equals the integral of $\min(k,(x-T)_+)$, where $k\ge 0$ and $x>0$. For $F(y)=\mu\{T<y\}$, the integral of $2F(y)-F(y-k)$ from zero to x is $x F(x)$. No atomlessness or density assumption is required.
-- source:
--   Fragment renewal subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/6adac6c6-a4cb-5237-8d20-a2dc357c8366 . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem size_bias_to_renewal {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → ℝ) (ht : Measurable T) (hn : ∀ a, 0 ≤ T a)
    (k x : ℝ) (hk : 0 ≤ k) (hx : 0 < x)
    (hb : (∫ a, (if T a < x then T a else 0) ∂μ) =
      ∫ a, min k (max (x - T a) 0) ∂μ) :
    let F := fun y => μ.real {a | T a < y}
    x * F x = ∫ y in (0:ℝ)..x, 2 * F y - F (y-k) := by sorry

end PrimeGap186
