-- Prove2me | Theorems.hex_55.hex_2e.Thm_NullConeBoundary_sharp_overlap_le_atom
-- name    : NullConeBoundary.sharp_overlap_le_atom
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:18:16.101599+00:00
-- url     : https://prove2.me/theorems/552ed15e-a0ea-4a3a-bc05-9bdfdb9e887a
-- title:
--   An area atom bounds the overlap of a sharp field
-- statement:
--   Let $\pi$ be a finite measure on $Y$, $a\colon Y\to\mathbb R$ a measurable label, and $S$ a symmetric complex-linear operator. Let $\psi$ be a unit eigenvector with eigenvalue $t$. Suppose $v(y)$ has norm at most one and is an eigenvector at $a(y)$ almost everywhere. If its squared overlap with $\psi$ is integrable, then
--
--   $$
--   \int |\langle\psi,v(y)\rangle|^2\,d\pi(y)\leq \pi(\{y:a(y)=t\}).
--   $$
--
--   The bound quantifies how much area mass is needed at the seed for a sharp-field comparison.
-- source:
--   Original Prove2Me boundary-saddle result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eqs. (D.48)–(D.49), https://arxiv.org/html/2611.34924v1#A4.E48.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Filter Set
open scoped Topology

theorem NullConeBoundary.sharp_overlap_le_atom {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y)
    (intQ : Integrable (fun y => ‖inner ℂ ψ (v y)‖^2) π) :
    (∫ y, ‖inner ℂ ψ (v y)‖^2 ∂π) ≤ π.real (area ⁻¹' {t}) := by sorry
