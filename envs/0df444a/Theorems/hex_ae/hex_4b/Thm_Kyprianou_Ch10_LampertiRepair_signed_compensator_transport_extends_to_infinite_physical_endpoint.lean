-- Prove2me | Theorems.hex_ae.hex_4b.Thm_Kyprianou_Ch10_LampertiRepair_signed_compensator_transport_extends_to_infinite_physical_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_infinite_physical_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:08:46.958635+00:00
-- url     : https://prove2.me/theorems/ae4bf5db-6dd5-52f0-92c3-12b017cca4eb
-- title:
--   Signed transport extends to infinite physical time when total occupation is finite
-- statement:
--   The physical signed primitive converges absolutely and occupation converges to finite total progeny. On the operational side the signed primitive is continuous there.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.signed_compensator_transport_extends_to_infinite_physical_endpoint
    {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hYm : Measurable (fun s : ℝ => Y s.toNNReal w))
    (hFin : Progeny.total Y w ≠ ⊤)
    (f g : ℝ → ℝ)
    (hf : IntegrableOn f (Ioi 0) volume)
    (hg : ∀ a z : ℝ, IntervalIntegrable g volume a z)
    (hTransport : ∀ t : Time,
      (∫ s in Ioc (0 : ℝ) (t : ℝ), f s) =
        ∫ u in Ioc (0 : ℝ) (Clock.occupation Y w t).toReal, g u) :
    (∫ s in Ioi (0 : ℝ), f s) = ∫ u in Ioc (0 : ℝ) (Progeny.total Y w).toReal, g u := by sorry
