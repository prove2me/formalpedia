-- Prove2me | Theorems.hex_bf.hex_db.Thm_NullConeGravity_schwarzschild_clock_second_moment
-- name    : NullConeGravity.schwarzschild_clock_second_moment
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T07:30:57.389359+00:00
-- url     : https://prove2.me/theorems/bfdbc4f6-4926-5e0d-b897-d354143491cc
-- title:
--   The focused Schwarzschild clock second-moment bound
-- statement:
--   Let a probability law carry an almost everywhere nonnegative area $A$ and a clock reading $U$ supported on $[0,\ell]$. Suppose $\epsilon<1$ and the focusing inequality $U\ge (1-\epsilon)\sqrt{A/(4\pi)}$ holds almost everywhere. Then $A\le 4\pi[\ell/(1-\epsilon)]^2$ almost everywhere, and $A$, $U$ and $U^2$ are integrable. For $r_h^2=\mathbb{E}[A]/(4\pi)$ the two moment bounds are $(1-\epsilon)^2r_h^2\le\mathbb{E}[U^2]\le\ell\mathbb{E}[U]$.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E55 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eqs. (5.21c)–(5.21d) and (5.55).

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory

theorem NullConeGravity.schwarzschild_clock_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (area clock : Ω → ℝ) (ε L : ℝ) (hε : ε < 1)
    (hArea : AEMeasurable area μ) (hClock : AEMeasurable clock μ)
    (areaNonnegative : ∀ᵐ x ∂μ, 0 ≤ area x)
    (clockSupport : ∀ᵐ x ∂μ, 0 ≤ clock x ∧ clock x ≤ L)
    (focusing : ∀ᵐ x ∂μ, (1 - ε) * Real.sqrt (area x / (4 * Real.pi)) ≤ clock x) :
    let r_h := Real.sqrt ((∫ x, area x ∂μ) / (4 * Real.pi))
    (∀ᵐ x ∂μ, area x ≤ (4 * Real.pi) * (L / (1 - ε)) ^ 2) ∧
    Integrable area μ ∧ Integrable clock μ ∧ Integrable (fun x => clock x ^ 2) μ ∧
    (1 - ε)^2 * r_h^2 ≤ (∫ x, clock x ^ 2 ∂μ) ∧
    (∫ x, clock x ^ 2 ∂μ) ≤ L * (∫ x, clock x ∂μ) := by sorry
