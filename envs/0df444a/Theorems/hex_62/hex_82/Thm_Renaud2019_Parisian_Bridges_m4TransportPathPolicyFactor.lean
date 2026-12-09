-- Prove2me | Theorems.hex_62.hex_82.Thm_Renaud2019_Parisian_Bridges_m4TransportPathPolicyFactor
-- name    : Renaud2019.Parisian.Bridges.m4TransportPathPolicyFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:26.641305+00:00
-- url     : https://prove2.me/theorems/62828fca-5dba-58e3-82f5-e692c5931b46
-- title:
--   Transport path policy factor
-- statement:
--   A chosen path-measurable grid policy may be transported to a stopped time. This equality is used only for the lower bound (chosen policy), not for a generic admissible policy with arbitrary original stopped history.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_71.hex_fc.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingWeightedTransition
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- A chosen path-measurable grid policy may be transported to a stopped
time. This equality is used only for the lower bound (chosen policy), not
for a generic admissible policy with arbitrary original stopped history. -/

theorem Renaud2019.Parisian.Bridges.m4TransportPathPolicyFactor {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (s : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0))) (d : Ω → ℝ≥0∞)
    (hd : Measurable[hS.measurableSpace] d)
    (G : (ℝ≥0 → ℝ) → ℝ≥0∞) (hg : Measurable G) :
    (∫⁻ ω, d ω * G (fun u => L.X (s ω+u) ω-L.X (s ω) ω) ∂P) =
      (∫⁻ ω, d ω ∂P)*(∫⁻ ω, G (fun u => L.X u ω) ∂P) := by sorry
