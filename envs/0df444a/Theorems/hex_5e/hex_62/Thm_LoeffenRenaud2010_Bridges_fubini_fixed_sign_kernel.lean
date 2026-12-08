-- Prove2me | Theorems.hex_5e.hex_62.Thm_LoeffenRenaud2010_Bridges_fubini_fixed_sign_kernel
-- name    : LoeffenRenaud2010.Bridges.fubini_fixed_sign_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:09:48.487643+00:00
-- url     : https://prove2.me/theorems/5e62a578-1661-59d1-b9d6-1c0e0de0933e
-- title:
--   Fixed-sign slices justify exchanging signed kernel integrals
-- statement:
--   Each slice has one sign, so its integrated norm is the absolute value of the ordinary slice integral.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.fubini_fixed_sign_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (K : α → β → ℝ) (H : β → ℝ)
    (hMeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    (hH : Integrable H ν)
    (hSlices : ∀ᵐ y ∂ν, Integrable (fun x => K x y) μ ∧
      ((∀ᵐ x ∂μ, 0 ≤ K x y) ∨ ∀ᵐ x ∂μ, K x y ≤ 0) ∧ (∫ x, K x y ∂μ) = H y) :
    Integrable (Function.uncurry K) (μ.prod ν) ∧
      (∫ x, (∫ y, K x y ∂ν) ∂μ) = ∫ y, H y ∂ν := by
  sorry
