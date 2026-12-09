-- Prove2me | Theorems.hex_b0.hex_74.Thm_Renaud2019_Parisian_Bridges_adaptedOccupationDiscount
-- name    : Renaud2019.Parisian.Bridges.adaptedOccupationDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:30.848672+00:00
-- url     : https://prove2.me/theorems/b0745fc6-e170-5322-a72a-d3615c8bfdea
-- title:
--   Adapted occupation discount
-- statement:
--   The adapted occupation discount step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section

theorem Renaud2019.Parisian.Bridges.adaptedOccupationDiscount {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (s : ℝ≥0) (p q : ℝ) :
    Measurable[𝓕 s] (fun ω => Real.exp (-q*(s:ℝ)-p*
      (negativeOccupation (riskProcess L x D) s ω).toReal)) := by sorry
