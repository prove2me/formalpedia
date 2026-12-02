-- Prove2me | Theorems.hex_7f.hex_f2.Thm_BareFunction_scalar_cauchy_to_limit
-- name    : BareFunction.scalar_cauchy_to_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:50.644418+00:00
-- url     : https://prove2.me/theorems/7ff21e14-17e1-5cae-90a9-32cb66deffe6
-- title:
--   Bare Function: scalar cauchy to limit
-- statement:
--   **Scalar Cauchy → limit.** Generic over codomain E and domain α.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L120-L200
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L120-L200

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
variable {E : Type*} [NormedAddCommGroup E]
set_option maxHeartbeats 6400000

theorem BareFunction.scalar_cauchy_to_limit
    [SecondCountableTopology E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℕ → α → E}
    (hf_memLp : ∀ n, MemLp (f n) p μ)
    (hf_cauchy : Tendsto (fun nm : ℕ × ℕ =>
      eLpNorm (f nm.1 - f nm.2) p μ) atTop (nhds 0)) :
    ∃ g : α → E,
      MemLp g p μ ∧
      Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (nhds 0) := by sorry
