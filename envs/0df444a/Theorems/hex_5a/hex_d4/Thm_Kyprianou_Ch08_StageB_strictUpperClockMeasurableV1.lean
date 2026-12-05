-- Prove2me | Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
-- name    : Kyprianou.Ch08.StageB.strictUpperClockMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:57:13.802948+00:00
-- url     : https://prove2.me/theorems/5ad41099-9adf-5713-917b-54b2aa570e00
-- title:
--   Measurability of strict first upward passage
-- statement:
--   For a real-valued right-continuous family indexed by nonnegative time, with each coordinate measurable, the strict upper passage clock at any real level is measurable, including its infinite value.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.strictUpperClockMeasurableV1 {Ω : Type} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hMeas : ∀ s, Measurable (X s))
    (hRC : ∀ ω s, ContinuousWithinAt (fun u => X u ω) (Ici s) s) (a : ℝ) :
    Measurable (tauPlus X a) := by sorry
