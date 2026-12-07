-- Prove2me | Theorems.hex_c9.hex_11.Thm_Kyprianou_Ch10_LampertiRepair_live_prefix_increment_product_recovers_next_joint_law
-- name    : Kyprianou.Ch10.LampertiRepair.live_prefix_increment_product_recovers_next_joint_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:28:20.959574+00:00
-- url     : https://prove2.me/theorems/c911bde8-53c0-55f7-b1b0-d2225245a846
-- title:
--   Decode the next live observation from the common prefix and increment product
-- statement:
--   Restrict both equal prefix laws to earlier survival, take their common product with the increment law, and map through the same reconstruction.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Function
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.live_prefix_increment_product_recovers_next_joint_law {Ω ξ T E : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace T] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure ξ) (μ : Measure ℝ)
    (X : Ω → T) (X' : ξ → T) (D : Ω → ℝ) (D' : ξ → ℝ)
    (hX : Measurable X) (hX' : Measurable X') (hD : Measurable D) (hD' : Measurable D')
    (Y : Ω → E) (Y' : ξ → E) (R : Set Ω) (R' : Set ξ)
    (B : Set T) (hB : MeasurableSet B)
    (decode : T × ℝ → E) (hDecode : Measurable decode)
    (hRead : ∀ᵐ w ∂(P.restrict R), decode (X w,D w) = Y w)
    (hRead' : ∀ᵐ w ∂(Q.restrict R'), decode (X' w,D' w) = Y' w)
    (hPrefix : Measure.map X P = Measure.map X' Q)
    (hL : Measure.map (fun w => (X w,D w)) (P.restrict R) =
      (Measure.map X (P.restrict (X ⁻¹' B))).prod μ)
    (hL' : Measure.map (fun w => (X' w,D' w)) (Q.restrict R') =
      (Measure.map X' (Q.restrict (X' ⁻¹' B))).prod μ) :
    Measure.map (fun w => (X w,Y w)) (P.restrict R) =
      Measure.map (fun w => (X' w,Y' w)) (Q.restrict R') := by sorry
