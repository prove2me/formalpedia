-- Prove2me | Theorems.hex_70.hex_65.Thm_Kyprianou_Ch10_LampertiRepair_uniform_section_moment_implies_product_integrability
-- name    : Kyprianou.Ch10.LampertiRepair.uniform_section_moment_implies_product_integrability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:26:43.760117+00:00
-- url     : https://prove2.me/theorems/7065615e-9e45-52b1-b0f4-c20c3c8e7230
-- title:
--   A uniform bound on section moments gives joint integrability
-- statement:
--   Product integrability follows from the individual integrable sections and their uniformly bounded first absolute moments.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.uniform_section_moment_implies_product_integrability {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (H : Ω × ξ → ℝ) (hH : Measurable H) (C : ℝ)
    (hSec : ∀ᵐ w ∂P, Integrable (fun z => H (w,z)) Q)
    (hBound : ∀ᵐ w ∂P, ∫ z, ‖H (w,z)‖ ∂Q ≤ C) :
    Integrable H (P.prod Q) := by sorry
