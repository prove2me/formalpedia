-- Prove2me | Theorems.hex_5c.hex_f0.Thm_Kyprianou_Ch10_LampertiRepair_product_compensated_history_identity_from_early_and_late_sections
-- name    : Kyprianou.Ch10.LampertiRepair.product_compensated_history_identity_from_early_and_late_sections
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:54:10.041791+00:00
-- url     : https://prove2.me/theorems/5cf0f4bd-3ef6-5d19-8871-9b8fd7cdad10
-- title:
--   An early and late section decomposition gives the full product-history identity
-- statement:
--   Restrict to the product cylinder, use Fubini, and split the original path event according to whether continuation has begun.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.product_compensated_history_identity_from_early_and_late_sections {Ω ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (D : Set Ω) (C : Set (Ω × ξ)) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (M N : Ω × ξ → ℝ) (hM : Integrable M (P.prod Q)) (hN : Integrable N (P.prod Q))
    (hBefore :
      (∫ w in D, (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) ∂P) =
        ∫ w in D, (∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) ∂P)
    (hAfter : ∀ᵐ w ∂(P.restrict Dᶜ),
      (∫ z in {z | (w,z) ∈ C}, M (w,z) ∂Q) =
        ∫ z in {z | (w,z) ∈ C}, N (w,z) ∂Q) :
    (∫ v in C, M v ∂(P.prod Q)) = ∫ v in C, N v ∂(P.prod Q) := by sorry
