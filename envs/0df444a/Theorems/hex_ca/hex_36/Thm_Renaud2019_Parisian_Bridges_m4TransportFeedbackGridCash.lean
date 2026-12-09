-- Prove2me | Theorems.hex_ca.hex_36.Thm_Renaud2019_Parisian_Bridges_m4TransportFeedbackGridCash
-- name    : Renaud2019.Parisian.Bridges.m4TransportFeedbackGridCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:01:12.647679+00:00
-- url     : https://prove2.me/theorems/ca360924-1210-5948-8df0-601297c214cd
-- title:
--   Transport feedback grid cash
-- statement:
--   A chosen zero-start finite feedback rule delayed to a finite stopped contact attains the exact product of its zero-start payoff and the weighted stopped contact probability.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_b2.hex_c8.Thm_Renaud2019_Parisian_Bridges_m4TransportFeedbackGridPolicy
import Theorems.hex_55.hex_be.Thm_Renaud2019_Parisian_Bridges_m4MeasurableFeedbackGridPayoff
import Theorems.hex_31.hex_8b.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyAtomicCash
import Theorems.hex_14.hex_e7.Thm_Renaud2019_Parisian_Bridges_m4NoDividendGridIntervalDiscount
import Theorems.hex_62.hex_82.Thm_Renaud2019_Parisian_Bridges_m4TransportPathPolicyFactor
import Theorems.hex_9c.hex_68.Thm_Renaud2019_Parisian_Bridges_progressiveOccupationDiscount
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section
set_option autoImplicit false

/-- A chosen zero-start finite feedback rule delayed to a finite stopped
contact attains the exact product of its zero-start payoff and the
weighted stopped contact probability. -/

theorem Renaud2019.Parisian.Bridges.m4TransportFeedbackGridCash {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x p q : ℝ) (s : Ω → ℝ≥0) (h : ℝ≥0) (hh : 0 < h) (n : ℕ) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (hContact : ∀ ω ∈ E, x+L.X (s ω) ω = 0)
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let g (i : ℕ) := (i:ℝ≥0)*h
    let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0
      (fun i b => b+a i (f (g i)-b))
    let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (f (g i)-B f i)
    let D0 (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
    let v (f : ℝ≥0 → ℝ) := ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
      (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => f t-D0 t f) (g i) ()).toReal))
    ∃ D, IsParisianPolicy L x D ∧ occupationPolicyValue L p q x D =
      (∫⁻ ω, if ω ∈ E then ENNReal.ofReal (Real.exp (-q*(s ω:ℝ)
        -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω).toReal)) else 0 ∂P) *
        (∫⁻ ω, v (fun t => L.X t ω) ∂P) := by sorry
