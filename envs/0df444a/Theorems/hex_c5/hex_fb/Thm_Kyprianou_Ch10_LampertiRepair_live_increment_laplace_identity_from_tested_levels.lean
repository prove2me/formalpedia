-- Prove2me | Theorems.hex_c5.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_live_increment_laplace_identity_from_tested_levels
-- name    : Kyprianou.Ch10.LampertiRepair.live_increment_laplace_identity_from_tested_levels
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:24:16.745476+00:00
-- url     : https://prove2.me/theorems/c5fbd285-4307-579c-9fbd-6c2b91dbbc11
-- title:
--   The tested level Laplace formula determines the surviving increment transform
-- statement:
--   Weight earlier observed paths by the reciprocal of the earlier Laplace test. The exact independence-shaped transform holds on every earlier event and the appropriate survival set.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.live_increment_laplace_identity_from_tested_levels {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (m₀ : MeasurableSpace Ω) (h₀ : m₀ ≤ m)
    (S R : Set Ω) (hS : @MeasurableSet Ω m₀ S) (hR : @MeasurableSet Ω m R) (hRS : R ⊆ S)
    (X Y : Ω → ℝ) (hX : @Measurable Ω ℝ m₀ _ X) (hY : @Measurable Ω ℝ m _ Y)
    (q ψΔ : ℝ)
    (hE : ∀ B : Set Ω, @MeasurableSet Ω m₀ B →
      (∫⁻ w in B, R.indicator (fun w => ENNReal.ofReal (Real.exp (-q * Y w))) w ∂P) =
      ∫⁻ w in B, S.indicator (fun w => ENNReal.ofReal (Real.exp (ψΔ - q * X w))) w ∂P)
    (A : Set Ω) (hA : @MeasurableSet Ω m₀ A) :
    (∫⁻ w in A ∩ R, ENNReal.ofReal (Real.exp (-q * (Y w-X w))) ∂P) =
      ENNReal.ofReal (Real.exp ψΔ) * P (A ∩ S) := by sorry
