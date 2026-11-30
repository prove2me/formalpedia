-- Prove2me | Theorems.hex_a0.hex_98.Thm_Kyprianou_Ch06_commonCountLimitProportionality
-- name    : Kyprianou.Ch06.commonCountLimitProportionality
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:19:17.737869+00:00
-- url     : https://prove2.me/theorems/a0983b5d-0853-528e-ba6f-5e2aeedb9706
-- title:
--   Proportionality of two rescaled common count limits
-- statement:
--   If two deterministic rescalings of common count approximations converge almost surely at a positive reference horizon and a second horizon, the second pair of limits is proportional, with the constant fixed by the ratio of expectations at the reference horizon.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem commonCountLimitProportionality {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (a b : ℕ → ℝ) (C D : ℕ → Omega → ℝ)
    (g h u v : Omega → ℝ)
    (hg : ∀ᵐ w ∂P, Tendsto (fun n => a n * C n w) atTop (nhds (g w)) ∧
      Tendsto (fun n => b n * C n w) atTop (nhds (h w)))
    (hu : ∀ᵐ w ∂P, Tendsto (fun n => a n * D n w) atTop (nhds (u w)) ∧
      Tendsto (fun n => b n * D n w) atTop (nhds (v w)))
    (hpos : 0 < P {w | 0 < g w})
    (hhn : ∀ᵐ w ∂P, 0 ≤ h w)
    (hmean : 0 < ∫ w, g w ∂P) :
    0 ≤ (∫ w, h w ∂P)/(∫ w, g w ∂P) ∧
      v =ᵐ[P] fun w => ((∫ x, h x ∂P)/(∫ x, g x ∂P)) * u w := by
  sorry
end Kyprianou.Ch06
