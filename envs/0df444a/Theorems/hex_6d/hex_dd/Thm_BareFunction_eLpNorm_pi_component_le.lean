-- Prove2me | Theorems.hex_6d.hex_dd.Thm_BareFunction_eLpNorm_pi_component_le
-- name    : BareFunction.eLpNorm_pi_component_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:49.211939+00:00
-- url     : https://prove2.me/theorems/6ddd9e9a-2e6b-5bd1-8de7-6f642a2384e5
-- title:
--   Bare Function: e Lp Norm pi component le
-- statement:
--   Component eLpNorm ≤ vector eLpNorm for Pi types.
--   For `Fin d → ℝ` with the sup norm, `‖f i‖ ≤ ‖f‖` is `norm_le_pi_norm`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L266-L269
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L266-L269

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

theorem BareFunction.eLpNorm_pi_component_le
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (i : Fin d) :
    eLpNorm (fun x => F x i) p μ ≤ eLpNorm F p μ := by sorry
