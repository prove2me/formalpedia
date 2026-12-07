-- Prove2me | Theorems.hex_67.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_original_population_clock_stops_and_transports_compensator
-- name    : Kyprianou.Ch10.LampertiRepair.original_population_clock_stops_and_transports_compensator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:50:39.849583+00:00
-- url     : https://prove2.me/theorems/679b959a-6dad-5cf7-a4fa-1c642acf4ce2
-- title:
--   The actual population clock agrees with its clipped inverse and transfers rewards before exit
-- statement:
--   Equality with the clipped population on the open physical interval suffices. The exact extended occupation and strict inverse agree before exit, the inverse clamped at exit stays correct at and after the endpoint, and the signed physical compensator transforms to operational time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_population_clock_stops_and_transports_compensator
    {Ω : Type*} (Y : Time → Ω → Mass) (ω : Ω)
    (w : ℝ → ℝ≥0) (b : Time) (hw : Measurable w)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (w r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal ω = w r) :
    ∃ inv : ℝ → ℝ, Measurable inv ∧
      (∀ t : Time, t ≤ b →
        Clock.occupation Y ω t = ENNReal.ofReal (∫ r in 0..(t : ℝ), (w r : ℝ))) ∧
      (∀ u : Time,
        min (Clock.inverse (Clock.occupation Y ω) (u : Mass)) (b : Mass) =
          ENNReal.ofReal (min (inv (u : ℝ)) (b : ℝ))) ∧
      (∀ (f : ℝ → ℝ) (_ : Measurable f) (t : Time) (_ : t ≤ b),
        (∫ r in Ioc 0 (t : ℝ), (Y r.toNNReal ω).toReal * f r) =
          ∫ v in Ioc 0 (∫ s in 0..(t : ℝ), (w s : ℝ)), f (inv v)) := by sorry
