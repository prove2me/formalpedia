-- Prove2me | Theorems.hex_88.hex_ae.Thm_Kyprianou_Ch06_WorkerC_indexedContactHeightRawPathFunctional
-- name    : Kyprianou.Ch06.WorkerC.indexedContactHeightRawPathFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:31:36.714681+00:00
-- url     : https://prove2.me/theorems/88ae1c5b-efcc-5f03-aded-133e84f9f9ff
-- title:
--   Measurable height sequence at raw-path contact times
-- statement:
--   Given measurable contact time functionals, the associated time-height sequence has a measurable raw-path functional agreeing with right-continuous path evaluations.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_ed.hex_a6.Thm_Kyprianou_Ch01_measurableDyadicCeilingRandomEvaluation
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- A measurable sequence of contact-time functionals admits measurable
height functionals agreeing with evaluation on right-continuous paths. -/

theorem Kyprianou.Ch06.WorkerC.indexedContactHeightRawPathFunctional (H : (NNReal → Real) → Nat → WithTop NNReal)
    (hH : Measurable H) :
    ∃ Y : (NNReal → Real) → Nat → NNReal × NNReal, Measurable Y ∧
      ∀ z : NNReal → Real,
        (∀ t, ContinuousWithinAt z (Ici t) t) → ∀ n,
        Y z n = ((H z n).untopD 0,(z ((H z n).untopD 0)).toNNReal) := by
  sorry
