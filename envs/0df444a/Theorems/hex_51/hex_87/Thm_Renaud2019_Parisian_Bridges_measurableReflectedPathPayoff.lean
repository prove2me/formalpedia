-- Prove2me | Theorems.hex_51.hex_87.Thm_Renaud2019_Parisian_Bridges_measurableReflectedPathPayoff
-- name    : Renaud2019.Parisian.Bridges.measurableReflectedPathPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:20:08.599987+00:00
-- url     : https://prove2.me/theorems/5187b22d-ee3c-54b8-a1cf-ba14f59e5df9
-- title:
--   Reflected occupation-discounted record payoff is measurable
-- statement:
--   Use the jointly measurable path evaluation and record clock, then extend the payoff off the bounded-right-continuous subtype.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Theorems.hex_ef.hex_a4.Thm_Renaud2019_Parisian_Bridges_dyadicStrictPassage
import Theorems.hex_06.hex_1c.Thm_Renaud2019_Parisian_Bridges_measurableCompactPathSup
import Theorems.hex_c4.hex_ac.Thm_Renaud2019_Parisian_Bridges_measurableENNRealExtendSubtype
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

/-- The exponentially weighted occupation payoff of a reflected path until
its original (unreflected) strict record clock. Measurability is secured on
all coordinate paths by extending the functional from the subtype of bounded
right-continuous paths; it is not assumed that the subtype is measurable. -/

theorem Renaud2019.Parisian.Bridges.measurableReflectedPathPayoff (p q b a : ℝ) :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ t, BddAbove (range (fun s : Icc (0 : ℝ≥0) t => f s.1))) →
        let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞)
        G f = if T = ⊤ then 0 else
          ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
            {s : ℝ | 0 < s ∧ s ≤ T.toReal ∧
              b+f s.toNNReal-(⨆ u : Icc (0 : ℝ≥0) s.toNNReal, f u.1) < 0}).toReal)) := by sorry
