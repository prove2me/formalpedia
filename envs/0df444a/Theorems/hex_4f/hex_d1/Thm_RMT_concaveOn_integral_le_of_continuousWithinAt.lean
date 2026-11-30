-- Prove2me | Theorems.hex_4f.hex_d1.Thm_RMT_concaveOn_integral_le_of_continuousWithinAt
-- name    : RMT.concaveOn_integral_le_of_continuousWithinAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:55.818842+00:00
-- url     : https://prove2.me/theorems/4fd1bac4-dec1-5f70-8521-93a2a0dd5c46
-- title:
--   RMT: concave On integral le of continuous Within At
-- statement:
--   Jensen's inequality for a concave function on a possibly non-closed convex domain.
--
--   Mathlib's packaged integral Jensen theorem assumes the domain is closed. For HDP Lemma 5.4.9 the
--   positive-definite cone is relatively open, so this variant uses closure of the hypograph and only
--   requires continuity within the domain at the mean.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L64-L118
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L64-L118

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]

theorem RMT.concaveOn_integral_le_of_continuousWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set E} {g : E → ℝ} {f : Ω → E}
    (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousWithinAt g s (∫ x, f x ∂μ))
    (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hfi : Integrable f μ)
    (hgi : Integrable (g ∘ f) μ) :
    (∫ x, g (f x) ∂μ) ≤ g (∫ x, f x ∂μ) := by sorry
