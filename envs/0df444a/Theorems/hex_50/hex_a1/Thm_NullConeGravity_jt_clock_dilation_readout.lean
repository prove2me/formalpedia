-- Prove2me | Theorems.hex_50.hex_a1.Thm_NullConeGravity_jt_clock_dilation_readout
-- name    : NullConeGravity.jt_clock_dilation_readout
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:47:34.672308+00:00
-- url     : https://prove2.me/theorems/50a1a28d-61c0-4917-a17b-9e09ea7ef916
-- title:
--   JT Eq. (2.15) — Dilation readout of clock phase states
-- statement:
--   For a $C^1$ complex clock profile $h$, write $F(x)=\int_0^x |h(u)|^2\,du$ and multiply it by $\exp(2\pi i n F(x))$. On the clock interval the change in the quadratic form of the symmetric dilation expression $-i\hbar(x\partial_x+1/2)$ is $2\pi n\hbar\int_0^\ell x|h(x)|^4\,dx$. For profiles supported in the allowed interval this is the readout in Eq. (2.15).
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eq. (2.15). https://arxiv.org/html/2611.34924v1#S2.E15

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Complex MeasureTheory
open scoped Interval ComplexConjugate

theorem NullConeGravity.jt_clock_dilation_readout (ℓ : ℝ) (h : ℝ → ℂ) (smooth : ContDiff ℝ 1 h) (ℏ : ℝ) (n : ℤ) :
    let F := fun x => ∫ u in (0 : ℝ)..x, ‖h u‖ ^ 2
    let k : ℂ := (2 * Real.pi * (n : ℝ) : ℝ)
    let ψ := fun x => h x * Complex.exp (k * (F x : ℂ) * Complex.I)
    let D := fun (f : ℝ → ℂ) (x : ℝ) =>
      -(Complex.I * (ℏ : ℂ)) * ((x : ℂ) * deriv f x + (1 / 2 : ℂ) * f x)
    (∫ x in (0 : ℝ)..ℓ, conj (ψ x) * D ψ x) - (∫ x in (0 : ℝ)..ℓ, conj (h x) * D h x) =
      k * (ℏ : ℂ) * ((∫ x in (0 : ℝ)..ℓ, x * ‖h x‖ ^ 4 : ℝ) : ℂ) := by sorry
