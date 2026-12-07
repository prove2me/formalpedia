-- Prove2me | Theorems.hex_64.hex_e7.Thm_Kyprianou_Ch10_LampertiRepair_finite_reverse_interior_preserves_one_sided_limits
-- name    : Kyprianou.Ch10.LampertiRepair.finite_reverse_interior_preserves_one_sided_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:49:31.868487+00:00
-- url     : https://prove2.me/theorems/64e7b0b3-7f48-5dab-ad92-abfdf8b2ab3b
-- title:
--   Finite live reverse time change preserves the one-sided limits and jump signs
-- statement:
--   The finite physical clock is approached from the correct side, and the original left limit is finite because there is no downward jump.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_reverse_interior_preserves_one_sided_limits (Y ℓ : Time → Mass) (A : Time → Mass) (L : Mass)
    (hMono : Monotone A)
    (hYR : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYL : ∀ t, 0 < t → Tendsto Y (𝓝[<] t) (𝓝 (ℓ t)))
    (hYJ : ∀ t, 0 < t → ℓ t ≤ Y t)
    (hLive : ∀ u : Time, (u : Mass) < L →
      Clock.inverse A (u : Mass) ≠ ⊤ ∧ Y (Clock.inverse A (u : Mass)).toNNReal ≠ ⊤)
    (hBand : ∀ u : Time, 0 < u → (u : Mass) < L →
      let a := (Clock.inverse A (u : Mass)).toNNReal
      0 < a ∧ (∀ r < a, A r < (u : Mass)) ∧ Tendsto A (𝓝[<] a) (𝓝 (u : Mass))) :
    let V (t : Time) := (Y (Clock.inverse A (t : Mass)).toNNReal).toReal
    let Vleft (t : Time) := (ℓ (Clock.inverse A (t : Mass)).toNNReal).toReal
    (∀ t : Time, (t : Mass) < L → ContinuousWithinAt V (Ici t) t) ∧
    ∀ t : Time, 0 < t → (t : Mass) < L →
      Tendsto V (𝓝[<] t) (𝓝 (Vleft t)) ∧ Vleft t ≤ V t := by
  sorry
