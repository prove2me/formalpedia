-- Prove2me | Theorems.hex_9f.hex_77.Thm_BareFunction_ae_eq_of_tendsto_eLpNorm_sub
-- name    : BareFunction.ae_eq_of_tendsto_eLpNorm_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:50.72624+00:00
-- url     : https://prove2.me/theorems/9f77ec13-2110-5fd9-ad34-5348a6aacba2
-- title:
--   Bare Function: ae eq of tendsto e Lp Norm sub
-- statement:
--   Lp limit uniqueness: if f_n → g₁ and f_n → g₂ in eLpNorm, then g₁ =ᵐ g₂.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L85-L116
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L85-L116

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

theorem BareFunction.ae_eq_of_tendsto_eLpNorm_sub
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℕ → α → E} {g₁ g₂ : α → E}
    (hf_aesm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (h1 : Tendsto (fun n => eLpNorm (f n - g₁) p μ) atTop (nhds 0))
    (h2 : Tendsto (fun n => eLpNorm (f n - g₂) p μ) atTop (nhds 0)) :
    g₁ =ᵐ[μ] g₂ := by sorry
