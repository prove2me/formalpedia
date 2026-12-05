-- Prove2me | Theorems.hex_d6.hex_89.Thm_Kyprianou_Ch08_StageB_p2m81_conditional_passage_limit_of_early_bound
-- name    : Kyprianou.Ch08.StageB.p2m81_conditional_passage_limit_of_early_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:17:22.841806+00:00
-- url     : https://prove2.me/theorems/d6893c38-8d39-5f64-9cce-575887c862b1
-- title:
--   Conditional passage limit from early/late decomposition
-- statement:
--   Suppose an event mass decomposes into a nonnegative early-crossing contribution and a late-crossing contribution equal to the exponential passage mass times a tilted integral over an increasing exhaustion of the sample space. If the early mass is bounded by an exponential decaying at a rate strictly greater than the passage mass, then the conditional mass tends to the unrestricted tilted integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology

/-- Combining a late-crossing tilt with a strictly faster early-crossing bound. -/

theorem Kyprianou.Ch08.StageB.p2m81_conditional_passage_limit_of_early_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set Ω) (hA : NullMeasurableSet A P)
    (L : ℝ → Set Ω) (hL : Monotone L)
    (hLm : ∀ a, NullMeasurableSet (L a) P)
    (hcover : (⋃ a, L a) = univ)
    (w : Ω → ℝ) (hw : Integrable w P)
    (N p E : ℝ → ℝ) (φ κ C : ℝ) (hgap : φ < κ)
    (hd : ∀ᶠ a in atTop, p a = Real.exp (-(φ * a)))
    (hs : ∀ᶠ a in atTop,
      N a = E a + Real.exp (-(φ * a)) * (∫ ω in A ∩ L a, w ω ∂P))
    (he : ∀ᶠ a in atTop, 0 ≤ E a ∧ E a ≤ Real.exp (C - κ * a)) :
    Tendsto (fun a => N a / p a) atTop (𝓝 (∫ ω in A, w ω ∂P)) := by sorry
