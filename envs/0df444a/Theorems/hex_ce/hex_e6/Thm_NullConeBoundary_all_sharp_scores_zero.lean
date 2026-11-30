-- Prove2me | Theorems.hex_ce.hex_e6.Thm_NullConeBoundary_all_sharp_scores_zero
-- name    : NullConeBoundary.all_sharp_scores_zero
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:07:40.077067+00:00
-- url     : https://prove2.me/theorems/cee69221-c889-435d-b745-6e402884fc02
-- title:
--   Zero integrated overlap for every test of a spectrally sharp field
-- statement:
--   Let $\pi$ be a measure on a measurable space $Y$ and let $a\colon Y\to\mathbb R$ be measurable with $a_*\pi$ absolutely continuous with respect to Lebesgue measure. Let $S$ be a symmetric complex-linear operator on a complex inner-product space $H$. Suppose a field $v\colon Y\to H$ satisfies $Sv(y)=a(y)v(y)$ for $\pi$-almost every $y$. Then for every fixed $e\in H$,
--
--   $$
--   \int_Y |\langle e,v(y)\rangle|^2\,d\pi(y)=0.
--   $$
--
--   The result applies even in a nonseparable space. It gives the overlap term for an exactly area-sharp family of probes in the null-cone cap comparison, with the absolutely continuous area marginal motivated by Appendix D.3, Eqs. (D.48)–(D.49), of Chandrasekaran’s paper.
-- source:
--   Original Prove2Me boundary-saddle result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eqs. (D.48)–(D.49), https://arxiv.org/html/2611.34924v1#A4.E48.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology

theorem NullConeBoundary.all_sharp_scores_zero {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Measure Y} {area : Y → ℝ} (meas : Measurable area)
    (regular : π.map area ≪ volume) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    (v : Y → H) (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y) (e : H) :
    (∫ y, ‖inner ℂ e (v y)‖^2 ∂π) = 0 := by sorry
