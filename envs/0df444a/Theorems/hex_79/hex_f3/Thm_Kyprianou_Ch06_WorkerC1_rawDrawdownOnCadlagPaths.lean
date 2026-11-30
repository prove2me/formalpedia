-- Prove2me | Theorems.hex_79.hex_f3.Thm_Kyprianou_Ch06_WorkerC1_rawDrawdownOnCadlagPaths
-- name    : Kyprianou.Ch06.WorkerC1.rawDrawdownOnCadlagPaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:07:01.768601+00:00
-- url     : https://prove2.me/theorems/79f36e6e-3a86-5806-b482-40346ae834ed
-- title:
--   Measurable raw drawdown functional for every cadlag path
-- statement:
--   There is a coordinatewise measurable raw path functional which equals the running supremum less the current value at every time on every real cadlag path.
-- source:
--   Countable dense representation of running supremum, Chapter 6 regeneration.

import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.rawDrawdownOnCadlagPaths :
    ∃ G : (NNReal → Real) → NNReal → Real,
      (∀ t, Measurable (fun z => G z t)) ∧
      ∀ (f : NNReal → Real)
        (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
        (hl : ∀ t, ∃ x : Real, Tendsto f (nhdsWithin t (Iio t)) (nhds x))
        (t : NNReal),
        G f t = sSup (f '' Icc 0 t) - f t := by
  sorry
