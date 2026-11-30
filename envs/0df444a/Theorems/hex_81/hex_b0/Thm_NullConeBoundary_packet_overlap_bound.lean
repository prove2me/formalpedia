-- Prove2me | Theorems.hex_81.hex_b0.Thm_NullConeBoundary_packet_overlap_bound
-- name    : NullConeBoundary.packet_overlap_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:07:44.836884+00:00
-- url     : https://prove2.me/theorems/81b097c2-9f1a-5513-b9ed-bb07a03b5371
-- title:
--   Bound on the integrated overlap of approximate eigenvectors
-- statement:
--   Let $\pi$ be a finite measure on $Y$ and let $a\colon Y\to\mathbb R$ be measurable. Let $S$ be a symmetric complex-linear operator on a complex inner-product space $H$, let $\psi$ be a unit eigenvector of $S$ with real eigenvalue $t$, and suppose $\|v(y)\|\leq 1$ for $\pi$-almost every $y$. Assume the squared overlap and the squared residual below are integrable. For every $r>0$,
--
--   $$
--   \int_Y |\langle\psi,v(y)\rangle|^2\,d\pi(y)
--   \leq \pi(\{y:|a(y)-t|\leq r\})
--   +\frac{1}{r^2}\int_Y\|Sv(y)-a(y)v(y)\|^2\,d\pi(y).
--   $$
--
--   This estimate quantifies the overlap available to probes that concentrate in the area label near a fixed state. It is an original consequence of symmetry and Cauchy–Schwarz motivated by the area marginal in Appendix D.3, Eqs. (D.48)–(D.49), of Chandrasekaran’s paper.
-- source:
--   Original Prove2Me boundary-saddle result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eqs. (D.48)–(D.49), https://arxiv.org/html/2611.34924v1#A4.E48.

import Mathlib.Analysis.InnerProductSpace.Adjoint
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

theorem NullConeBoundary.packet_overlap_bound {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H}
    (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (intQ : Integrable (fun y => ‖inner ℂ ψ (v y)‖^2) π)
    (intE : Integrable (fun y => ‖S (v y) - (area y : ℂ) • v y‖^2) π)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, ‖inner ℂ ψ (v y)‖^2 ∂π) ≤ π.real { y | |t - area y| ≤ r } +
      (∫ y, ‖S (v y) - (area y : ℂ) • v y‖^2 ∂π) / r^2 := by sorry
