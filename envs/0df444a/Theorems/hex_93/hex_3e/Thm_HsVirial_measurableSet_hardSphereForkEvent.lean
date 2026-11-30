-- Prove2me | Theorems.hex_93.hex_3e.Thm_HsVirial_measurableSet_hardSphereForkEvent
-- name    : HsVirial.measurableSet_hardSphereForkEvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:18.476162+00:00
-- url     : https://prove2.me/theorems/933e6034-9f82-5010-b084-c9d9cde18f1b
-- title:
--   Hs Virial: measurable Set hard Sphere Fork Event
-- statement:
--   The Hs Virial construction uses the measurable Set hard Sphere Fork Event property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L214-L223
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L214-L223

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measurableSet_hardSphereForkEvent {k : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) (a b c : Fin k) :
    MeasurableSet (hardSphereForkEvent T a b c) := by sorry
