-- Prove2me | Theorems.hex_93.hex_cd.Thm_Kyprianou_Ch10_LampertiRepair_measurable_mass_evaluation_at_true_extended_stopping_time
-- name    : Kyprianou.Ch10.LampertiRepair.measurable_mass_evaluation_at_true_extended_stopping_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:55:41.912887+00:00
-- url     : https://prove2.me/theorems/93cdb8c9-58de-5224-a543-32b9c7849925
-- title:
--   The actual mass readout has a measurable version in the true extended stopped history
-- statement:
--   Use an uncapped right dyadic limit, compare it with later finite caps on every stopping slice, and take the right-continuous filtration intersection.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch10.LampertiRepair.measurable_mass_evaluation_at_true_extended_stopping_time {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (Y : Time → Ω → Mass)
    (hAd : ∀ t, Measurable[F.rightCont t] (Y t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (θ : Ω → Mass) (hθ : IsStoppingTime F.rightCont θ) :
    ∃ V : Ω → Mass, Measurable[hθ.measurableSpace] V ∧
      ∀ᵐ w ∂P, V w = if θ w = ⊤ then 0 else Y (θ w).toNNReal w := by sorry
