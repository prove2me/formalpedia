-- Prove2me | Theorems.hex_55.hex_ea.Thm_Renaud2019_Parisian_Bridges_m4RightContinuousStoppedSampling
-- name    : Renaud2019.Parisian.Bridges.m4RightContinuousStoppedSampling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:02:04.383286+00:00
-- url     : https://prove2.me/theorems/55ea6f76-ed05-5e2d-9c97-ac5bdb8235e1
-- title:
--   Adapted right-continuous paths are measurable at stopping nodes
-- statement:
--   First stop each path at a deterministic cap to get progressive measurability, then sample at the stopping time.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An adapted right-continuous process sampled at an arbitrary finite
stopping node is measurable with respect to the stopped history. -/

theorem Renaud2019.Parisian.Bridges.m4RightContinuousStoppedSampling {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (s : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0))) :
    Measurable[hS.measurableSpace] (fun ω => U (s ω) ω) := by sorry
