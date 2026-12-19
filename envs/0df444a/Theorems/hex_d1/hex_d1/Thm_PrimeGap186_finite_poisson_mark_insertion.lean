-- Prove2me | Theorems.hex_d1.hex_d1.Thm_PrimeGap186_finite_poisson_mark_insertion
-- name    : PrimeGap186.finite_poisson_mark_insertion
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:23:34.098655+00:00
-- url     : https://prove2.me/theorems/d1d1007f-6e92-56e2-8d08-27d33266a67e
-- title:
--   Weighted Poisson insertion for arbitrary finite intensity
-- statement:
--   For any finite intensity on the real line, sample a Poisson number of independent locations and weight each atom by its positive part. Integrating the mass of a measurable set times any nonnegative measurable test of the configuration equals integrating that test after inserting a new weighted atom, multiplied by its mass in the set and integrated against the intensity. No boundedness of the test or positive lower bound on the intensity mass is assumed.
-- source:
--   Single-band insertion subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/0a0a6d2b-57e3-5ea4-a661-e4d99801f56c . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal

namespace PrimeGap186

theorem finite_poisson_mark_insertion (μ : FiniteMeasure ℝ) (S : Set ℝ)
    (hs : MeasurableSet S) (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a : FiniteMeasure ℝ, (a : Measure ℝ) S * f a ∂finitePoissonLaw μ) =
    ∫⁻ a, ∫⁻ u, let b := weightedEmpirical 1 (fun _ => u);
                  (b : Measure ℝ) S * f (b + a) ∂(μ : Measure ℝ) ∂finitePoissonLaw μ := by sorry

end PrimeGap186
