-- Prove2me | Theorems.hex_b8.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_first_band_exit_and_clipped_path_weight
-- name    : Kyprianou.Ch10.LampertiRepair.actual_population_first_band_exit_and_clipped_path_weight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:20:46.243231+00:00
-- url     : https://prove2.me/theorems/b8d1cd5e-58ff-56a3-9168-4985493a683e
-- title:
--   The original population has a genuine bounded positive-band exit and a measurable clipped weight
-- statement:
--   Use the actual natural history to stop on the first strict exit from a finite positive band, capped by a deterministic physical time. A jointly measurable path version provides a strictly positive clipped weight agreeing with every earlier point of the original path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_population_first_band_exit_and_clipped_path_weight
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (F : Filtration Time m)
    (hF : ∀ t, F t = naturalPast Y t)
    (x d D T : Time) (hd : 0 < d) (hdD : d ≤ D) :
    ∃ (b : Ω → Mass) (wgt : Ω → ℝ → ℝ≥0),
      IsStoppingTime F.rightCont b ∧ (∀ w, b w ≤ (T : Mass)) ∧
      (∀ w, Measurable (wgt w)) ∧
      (∀ w a z, IntervalIntegrable (fun r => (wgt w r : ℝ)) volume a z) ∧
      (∀ w r, d ≤ wgt w r ∧ wgt w r ≤ D) ∧
      ∀ᵐ w ∂Y.law x,
        (b w = min (sInf {v : Mass | v ≠ ⊤ ∧
          (Y.process v.toNNReal w < (d : Mass) ∨ (D : Mass) < Y.process v.toNNReal w)}) (T : Mass)) ∧
        ∀ r ∈ Ioo (0 : ℝ) (b w).toReal, Y.process r.toNNReal w = wgt w r := by sorry
