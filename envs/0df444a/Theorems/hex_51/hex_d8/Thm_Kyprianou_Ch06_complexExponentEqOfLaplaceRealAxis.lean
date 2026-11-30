-- Prove2me | Theorems.hex_51.hex_d8.Thm_Kyprianou_Ch06_complexExponentEqOfLaplaceRealAxis
-- name    : Kyprianou.Ch06.complexExponentEqOfLaplaceRealAxis
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:12:34.734391+00:00
-- url     : https://prove2.me/theorems/51d89623-53d6-58e7-a774-56705df36501
-- title:
--   Complex killed exponents identified by their positive real Laplace values
-- statement:
--   Given a family of finite nonnegative marginal laws with exponential transforms, and a candidate exponent with analytic exponentials, equality on the positive real axis implies equality on the closed right half-plane.
-- source:
--   Kyprianou (2006), Exercise 6.5; finite measure Laplace identity and exponent uniqueness.

import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem complexExponentEqOfLaplaceRealAxis {Omega : Type} [MeasurableSpace Omega]
    (M : NNReal → Measure Omega) (Y : NNReal → Omega → ℝ)
    (hM : ∀ t, IsFiniteMeasure (M t))
    (hY : ∀ t, AEMeasurable (Y t) (M t))
    (hNonneg : ∀ t, ∀ᵐ w ∂M t, 0 ≤ Y t w)
    (f g : ℂ → ℂ)
    (hLaw : ∀ (t : NNReal) (z : ℂ), 0 ≤ z.re →
      (∫ w, Complex.exp (-z * (Y t w : ℂ)) ∂M t) =
        Complex.exp (-((t:ℝ):ℂ) * f z))
    (hRegular : ∀ t : NNReal, DiffContOnCl ℂ
      (fun z => Complex.exp (-((t:ℝ):ℂ) * g z)) {z : ℂ | 0 < z.re})
    (hReal : ∀ q : ℝ, 0 < q → f (q:ℂ) = g (q:ℂ)) :
    ∀ z : ℂ, 0 ≤ z.re → f z = g z := by
  sorry
end Kyprianou.Ch06
