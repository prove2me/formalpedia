-- Prove2me | Theorems.hex_61.hex_c0.Thm_BareFunction_eLpNorm_pi_le_sum_component
-- name    : BareFunction.eLpNorm_pi_le_sum_component
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:51.324168+00:00
-- url     : https://prove2.me/theorems/61c0f3c0-b224-5ef0-9ec7-ab2b3bf62ef8
-- title:
--   Bare Function: e Lp Norm pi le sum component
-- statement:
--   Vector eLpNorm ≤ sum of component eLpNorms for Pi-valued functions.
--   Uses `eLpNorm_mono_real` for the pointwise bound together with
--   `eLpNorm_sum_le` for ℝ-valued functions, avoiding Pi instance synthesis.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L220-L248
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L220-L248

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
set_option maxHeartbeats 3200000

theorem BareFunction.eLpNorm_pi_le_sum_component
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {F : α → (Fin d → ℝ)}
    (hF_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) μ) :
    eLpNorm F p μ ≤ ∑ i : Fin d, eLpNorm (fun x => F x i) p μ := by sorry
