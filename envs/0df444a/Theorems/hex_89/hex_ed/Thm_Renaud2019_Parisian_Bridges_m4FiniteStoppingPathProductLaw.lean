-- Prove2me | Theorems.hex_89.hex_ed.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPathProductLaw
-- name    : Renaud2019.Parisian.Bridges.m4FiniteStoppingPathProductLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:14:06.789624+00:00
-- url     : https://prove2.me/theorems/89ed5944-5570-5bbb-a1c0-3ebcb73597a3
-- title:
--   Arbitrary stopped-state and full shifted Lévy path product law
-- statement:
--   The Proved Avram whole-path strong Markov theorem is stated for arbitrary stopped events. Apply it to each preimage of a measurable set under stopped state, then compare the two probability measures on measurable rectangles.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The restarted Lévy path is independent of every measurable stopped
state, not just of one indicator or of the deterministic reserve. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteStoppingPathProductLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (s : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0)))
    {E : Type*} [MeasurableSpace E] (d : Ω → E) (hd : Measurable[hS.measurableSpace] d) :
    P.map (fun ω => (d ω, fun u => L.X (s ω + u) ω - L.X (s ω) ω)) =
      (P.map d).prod (P.map (fun ω u => L.X u ω)) := by sorry
