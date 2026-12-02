-- Prove2me | Theorems.hex_a9.hex_fe.Thm_BareFunction_tendsto_eLpNorm_pi_component
-- name    : BareFunction.tendsto_eLpNorm_pi_component
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:51.131436+00:00
-- url     : https://prove2.me/theorems/a9fe1f03-8c50-5c68-8fdc-2942d2b856a7
-- title:
--   Bare Function: tendsto e Lp Norm pi component
-- statement:
--   Vector eLpNorm convergence → component eLpNorm convergence.
--   Uses `eLpNorm_pi_component_le` via an explicit function equality to avoid
--   expensive defeq checks.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L282-L298
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L282-L298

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
set_option maxHeartbeats 800000

theorem BareFunction.tendsto_eLpNorm_pi_component
    {p : ℝ≥0∞}
    {G : ℕ → α → (Fin d → ℝ)} {Gext : α → (Fin d → ℝ)}
    (hG_tendsto : Tendsto (fun n => eLpNorm (fun x => G n x - Gext x) p μ) atTop (nhds 0))
    (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => G n x i - Gext x i) p μ) atTop (nhds 0) := by sorry
