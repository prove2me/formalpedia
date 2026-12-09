-- Prove2me | Theorems.hex_7e.hex_4f.Thm_Renaud2019_Parisian_Bridges_shiftedKilledPathPayoff
-- name    : Renaud2019.Parisian.Bridges.shiftedKilledPathPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:45.308842+00:00
-- url     : https://prove2.me/theorems/7e4fbc83-8d82-5d09-9d5c-a243f18b8f02
-- title:
--   Parisian payoff restarts before an upper crossing
-- statement:
--   Translate the strict crossing clock and split the occupied time; an infinite crossing time continues to give zero payoff.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_ed.hex_89.Thm_Renaud2019_Parisian_Bridges_shiftedNegativeOccupation
import Theorems.hex_c1.hex_2f.Thm_Renaud2019_Parisian_Bridges_deterministicUpperPassageRestart
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.shiftedKilledPathPayoff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q a x : ℝ) (hx : x ≤ a) (w : Ω) (s : ℝ≥0)
    (G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hG : ∀ (y : ℝ) (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
      let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < y+f t), (t : ℝ≥0∞)
      G (y,f) = if T = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
          {u : ℝ | 0 < u ∧ u ≤ T.toReal ∧ y+f u.toNNReal < 0}).toReal)))
    (hs : (s:ℝ≥0∞) < firstUp L x a w) :
    let T := firstUp L x a w
    let A (t : ℝ≥0) := (negativeOccupation (fun u (_ : Unit) => x+L.X u w) t ()).toReal
    G (x+L.X s w, fun u => L.X (s+u) w - L.X s w) =
      if T = ⊤ then 0 else ENNReal.ofReal (Real.exp (-q*(T.toReal-(s:ℝ))-p*(A T.toNNReal-A s))) := by sorry
