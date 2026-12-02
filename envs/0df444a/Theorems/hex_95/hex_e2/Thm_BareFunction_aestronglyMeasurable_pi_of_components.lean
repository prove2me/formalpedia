-- Prove2me | Theorems.hex_95.hex_e2.Thm_BareFunction_aestronglyMeasurable_pi_of_components
-- name    : BareFunction.aestronglyMeasurable_pi_of_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:51.975226+00:00
-- url     : https://prove2.me/theorems/95e27a81-a083-5a7b-ad19-ae6ef0a969b3
-- title:
--   Bare Function: aestrongly Measurable pi of components
-- statement:
--   AEStronglyMeasurable for a Pi-valued function from its components.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L258-L262
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L258-L262

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}

theorem BareFunction.aestronglyMeasurable_pi_of_components
    {F : α → (Fin d → ℝ)}
    (hF_comp : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    AEStronglyMeasurable F μ := by sorry
