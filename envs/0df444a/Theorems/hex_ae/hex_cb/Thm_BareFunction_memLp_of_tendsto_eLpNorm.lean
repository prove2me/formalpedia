-- Prove2me | Theorems.hex_ae.hex_cb.Thm_BareFunction_memLp_of_tendsto_eLpNorm
-- name    : BareFunction.memLp_of_tendsto_eLpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:50.598518+00:00
-- url     : https://prove2.me/theorems/aecb0740-bb36-5aa6-830b-181ff5290d4c
-- title:
--   Bare Function: mem Lp of tendsto e Lp Norm
-- statement:
--   If `f n → g` in eLpNorm and each `f n ∈ Lp`, then `g ∈ Lp`,
--   provided `g` is AEStronglyMeasurable. Avoids the `Lp` type entirely.
--
--   The key observation: `eLpNorm (f n - g) → 0` means `eLpNorm (f N - g) < 1` for
--   some `N`. Then `eLpNorm g ≤ eLpNorm (f N - g) + eLpNorm (f N) < ∞`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L65-L82
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L65-L82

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

theorem BareFunction.memLp_of_tendsto_eLpNorm
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → α → E} {g : α → E}
    (hf_memLp : ∀ n, MemLp (f n) p μ)
    (hg_aesm : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (nhds 0)) :
    MemLp g p μ := by sorry
