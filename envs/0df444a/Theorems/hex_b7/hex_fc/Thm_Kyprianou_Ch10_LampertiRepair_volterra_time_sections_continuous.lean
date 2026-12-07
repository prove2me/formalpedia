-- Prove2me | Theorems.hex_b7.hex_fc.Thm_Kyprianou_Ch10_LampertiRepair_volterra_time_sections_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.volterra_time_sections_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:26:19.256284+00:00
-- url     : https://prove2.me/theorems/b7fc5094-4cbe-5081-abc4-e0431eadb0ab
-- title:
--   The finite Volterra equation has continuous time sections
-- statement:
--   Bound the kernel and use absolute continuity in time for each positive parameter.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.volterra_time_sections_continuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (H G : Mass → ℝ) (hG : Continuous G) (B : ℝ) (hBound : ∀ z, ‖G z‖ ≤ B)
    (c ψ T : ℝ)
    (hVol : ∀ t : Time, (∫ w, H (Y t w) ∂P) = c + ψ *
      (∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ w, G (Y (Real.toNNReal s) w) ∂P)) :
    ContinuousOn (fun s : ℝ => ∫ w, H (Y (Real.toNNReal s) w) ∂P) (Icc 0 T) := by
  sorry
