-- Prove2me | Theorems.hex_98.hex_1e.Thm_NullConeBoundary_localizing_packets_lose_seed
-- name    : NullConeBoundary.localizing_packets_lose_seed
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:33:53.832474+00:00
-- url     : https://prove2.me/theorems/981ed2f9-e79b-423f-99dd-eb219db08362
-- title:
--   Vanishing mean-square spectral residual forces vanishing seed overlap
-- statement:
--   Let $a\colon Y\to\mathbb R$ be measurable on a finite measure space $(Y,\pi)$ with $\pi(a=t)=0$. Let $S$ be a symmetric complex-linear operator and $\psi$ a unit eigenvector at $t$. Let $v_k$ be fields with $\|v_k(y)\|\leq1$ almost everywhere and with integrable squared overlap and squared spectral residual. Along any filter on the index set, if
--
--   $$
--   \int\|Sv_k(y)-a(y)v_k(y)\|^2\,d\pi(y)\longrightarrow0,
--   $$
--
--   then
--
--   $$
--   \int |\langle\psi,v_k(y)\rangle|^2\,d\pi(y)\longrightarrow0.
--   $$
--
--   The limit theorem applies to cutoff families of approximate area eigenvectors with a fixed area law.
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

theorem NullConeBoundary.localizing_packets_lose_seed {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {κ : Type*} {F : Filter κ}
    {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ} (meas : Measurable area)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H} (unit : ‖ψ‖ = 1)
    {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ) (noAtom : ∀ᵐ y ∂π, area y ≠ t)
    (v : κ → Y → H) (normBound : ∀ k, ∀ᵐ y ∂π, ‖v k y‖ ≤ 1)
    (intQ : ∀ k, Integrable (fun y => ‖inner ℂ ψ (v k y)‖^2) π)
    (intE : ∀ k, Integrable (fun y => ‖S (v k y) - (area y : ℂ) • v k y‖^2) π)
    (localizes : Tendsto (fun k => ∫ y, ‖S (v k y) - (area y : ℂ) • v k y‖^2 ∂π) F (𝓝 0)) :
    Tendsto (fun k => ∫ y, ‖inner ℂ ψ (v k y)‖^2 ∂π) F (𝓝 0) := by sorry
