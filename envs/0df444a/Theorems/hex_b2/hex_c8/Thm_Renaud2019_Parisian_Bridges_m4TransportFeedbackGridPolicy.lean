-- Prove2me | Theorems.hex_b2.hex_c8.Thm_Renaud2019_Parisian_Bridges_m4TransportFeedbackGridPolicy
-- name    : Renaud2019.Parisian.Bridges.m4TransportFeedbackGridPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:53:21.271882+00:00
-- url     : https://prove2.me/theorems/b2c8421b-f902-5805-aba8-f722e15d4c0e
-- title:
--   Transport feedback grid policy
-- statement:
--   A chosen funded zero-start feedback grid can actually be delayed until a stopping contact. It is switched off outside the contact event. Its actions are measurable in the stopped node histories.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_e7.hex_55.Thm_Renaud2019_Parisian_Bridges_m4FeedbackGridActionMeasurable
import Theorems.hex_55.hex_ea.Thm_Renaud2019_Parisian_Bridges_m4RightContinuousStoppedSampling
import Theorems.hex_2e.hex_2b.Thm_Renaud2019_Parisian_Bridges_m4OrderedFiniteGridSums
import Theorems.hex_0d.hex_e1.Thm_Renaud2019_Parisian_Bridges_m4MaskStoppedGridPayments
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- A chosen funded zero-start feedback grid can actually be delayed
until a stopping contact. It is switched off outside the contact event.
Its actions are measurable in the stopped node histories. -/

theorem Renaud2019.Parisian.Bridges.m4TransportFeedbackGridPolicy {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (s : Ω → ℝ≥0) (h : ℝ≥0) (hh : 0 < h) (n : ℕ)
    (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (hContact : ∀ ω ∈ E, x+L.X (s ω) ω = 0)
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let R (i : ℕ) (ω : Ω) := L.X (g i ω) ω-L.X (s ω) ω
    let B : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun i b ω => b ω+a i (R i ω-b ω))
    let d (i : ℕ) (ω : Ω) := a i (R i ω-B i ω)
    let D (t : ℝ≥0) (ω : Ω) := ∑ i : Fin n, if g i ω < t then E.indicator (d i) ω else 0
    IsParisianPolicy L x D ∧ (∀ t ω, t ≤ s ω → D t ω = 0) ∧
    (∀ ω u, ω ∈ E → D (s ω+u) ω = ∑ i : Fin n, if (i:ℝ≥0)*h < u then d i ω else 0) ∧
    (∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) = Measure.sum (fun i : Fin n =>
      ENNReal.ofReal (E.indicator (d i) ω) • Measure.dirac (g i ω:ℝ))) ∧
    ∀ i, Measurable[(hS i).measurableSpace] (d i) := by sorry
