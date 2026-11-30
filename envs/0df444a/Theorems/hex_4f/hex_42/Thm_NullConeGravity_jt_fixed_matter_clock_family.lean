-- Prove2me | Theorems.hex_4f.hex_42.Thm_NullConeGravity_jt_fixed_matter_clock_family
-- name    : NullConeGravity.jt_fixed_matter_clock_family
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:20:31.450539+00:00
-- url     : https://prove2.me/theorems/4f429224-c1f5-5638-974b-57eef122e8d9
-- title:
--   Infinite JT clock family with one fixed matter state
-- statement:
--   Fix a clock window $(0,\ell]$ with $\ell>0$, a continuous compactly supported scalar clock profile normalized on that window, and one unit vector in the matter Hilbert space. Varying the clock phase by the integral of the initial clock density gives an orthonormal family indexed by the integers in the window's $L^2$ space of matter-valued wavefunctions. Each member has the original clock probability on every test set, and the window Hilbert space is infinite-dimensional.
-- source:
--   Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (2.13b) and (2.14a)–(2.14c). https://arxiv.org/html/2611.34924v1#S2.E14.1

import Theorems.hex_f7.hex_10.Thm_XerothNullConeClock_jt_clock_phase_preparations
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Complex AddCircle
open scoped Interval ComplexConjugate InnerProductSpace

theorem NullConeGravity.jt_fixed_matter_clock_family {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ℓ : ℝ) (hℓ : 0 < ℓ) (h : ℝ → ℂ)
    (hh : Continuous h) (compact : HasCompactSupport h)
    (normalization : (∫ u in (0 : ℝ)..ℓ, ‖h u‖ ^ 2) = 1)
    (ξ : H) (hξ : ‖ξ‖ = 1) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 ℓ)
    let F := fun u => ∫ v in (0 : ℝ)..u, ‖h v‖ ^ 2
    ∃ ψ : ℤ → Lp H 2 μ,
      Orthonormal ℂ ψ ∧
      (∀ n, ∀ᵐ u ∂μ, ψ n u = (h u * fourier n (F u : AddCircle (1 : ℝ))) • ξ) ∧
      (∀ n (s : Set ℝ), (∫ u in s, ‖ψ n u‖ ^ 2 ∂μ) = ∫ u in s, ‖h u‖ ^ 2 ∂μ) ∧
      ¬ FiniteDimensional ℂ (Lp H 2 μ) := by sorry
