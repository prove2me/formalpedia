-- Prove2me | Theorems.hex_52.hex_a0.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanSequence
-- name    : Renaud2019.Parisian.Bridges.m4FiniteBellmanSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:20.135311+00:00
-- url     : https://prove2.me/theorems/52a08a99-a82d-5ded-b47c-f68f76741876
-- title:
--   Finite-grid Bellman envelopes are measurable, monotone and finite
-- statement:
--   Use the measurable one-interval kernel, equivalence of real and rational funded payments, and a linear-growth induction.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Finite-horizon Parisian Bellman envelopes are measurable, monotone,
and finite for all reserves; they use only one-interval Lévy and
occupation kernels. Both real and rational actions give the same envelope. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteBellmanSequence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let w (z : ℝ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal))
    let C (V : ℝ → ℝ≥0∞) (z : ℝ) := ∫⁻ ω, w z ω * V (z+L.X h ω) ∂P
    let V : ℕ → ℝ → ℝ≥0∞ := Nat.rec (fun _ => 0) (fun _ B x =>
      ⨆ d : ℚ, if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x then
        ENNReal.ofReal (d:ℝ)+C B (x-(d:ℝ)) else 0)
    ∀ j, Measurable (V j) ∧ Monotone (V j) ∧ (∀ x, V j x ≠ ⊤) ∧
      ∀ x, V (j+1) x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x),
        ENNReal.ofReal d+C (V j) (x-d) := by sorry
