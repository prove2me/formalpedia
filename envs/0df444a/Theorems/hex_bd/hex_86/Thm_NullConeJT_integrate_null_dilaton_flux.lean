-- Prove2me | Theorems.hex_bd.hex_86.Thm_NullConeJT_integrate_null_dilaton_flux
-- name    : NullConeJT.integrate_null_dilaton_flux
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:35:46.773373+00:00
-- url     : https://prove2.me/theorems/bd86a13b-3e17-5b3a-8024-367e7f32ee58
-- title:
--   JT gravity §2.1 — Integrate the null dilaton equation
-- statement:
--   Along an affine interval $[0,U]$, suppose the dilaton has continuous slope and its second derivative is minus the square of a continuous matter slope on the interior. Relative to the affine vacuum profile with the same initial value and slope, its endpoint change is $-\int_0^U(U-u)(\partial_u\varphi)^2\,\mathrm du$. In particular the endpoint cannot increase.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.5), integrated null constraint. https://arxiv.org/html/2611.34924v1#S2.E5

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory Set

theorem NullConeJT.integrate_null_dilaton_flux (U : ℝ) (nonneg : 0 ≤ U) (Φ slope matterSlope : ℝ → ℝ)
    (dΦ : ∀ t ∈ Icc 0 U, HasDerivAt Φ (slope t) t)
    (regularSlope : ContinuousOn slope (Icc 0 U))
    (regularMatterSlope : ContinuousOn matterSlope (Icc 0 U))
    (constraint : ∀ t ∈ Ioo 0 U, HasDerivAt slope (-((matterSlope t) ^ 2)) t) :
    Φ U - (Φ 0 + U * slope 0) = -(∫ t in 0..U, (U - t) * (matterSlope t) ^ 2) ∧
    Φ U ≤ Φ 0 + U * slope 0 := by sorry
