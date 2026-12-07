-- Prove2me | Theorems.hex_9b.hex_f0.Thm_Kyprianou_Ch10_LampertiRepair_signed_compensator_transport_extends_to_finite_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_finite_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:08:13.421148+00:00
-- url     : https://prove2.me/theorems/9bf07a95-7c4f-5e68-9643-ac24064f136a
-- title:
--   Signed transport extends to a finite physical endpoint with finite occupation
-- statement:
--   Earlier rational occupation prefixes give left continuity up to the endpoint even at killing. Both signed primitives converge at their finite cutoffs, hence the earlier equality extends.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Topology

theorem Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_finite_endpoint
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hFin : Clock.occupation Y w b ≠ ⊤)
    (f g : ℝ → ℝ)
    (hf : ∀ a z : ℝ, IntervalIntegrable f volume a z)
    (hg : ∀ a z : ℝ, IntervalIntegrable g volume a z)
    (hTransport : ∀ t < b,
      (∫ s in Ioc (0 : ℝ) (t : ℝ), f s) =
        ∫ u in Ioc (0 : ℝ) (Clock.occupation Y w t).toReal, g u) :
    (∫ s in Ioc (0 : ℝ) (b : ℝ), f s) =
      ∫ u in Ioc (0 : ℝ) (Clock.occupation Y w b).toReal, g u := by sorry
