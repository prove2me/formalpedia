-- Prove2me | Theorems.hex_a8.hex_4b.Thm_Kyprianou_Ch08_StageB_competingReserveLeftLimitAndUniqueJumpV1
-- name    : Kyprianou.Ch08.StageB.competingReserveLeftLimitAndUniqueJumpV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:48:59.537713+00:00
-- url     : https://prove2.me/theorems/a84b4543-881b-5427-9448-cf5ae5592568
-- title:
--   Competing Reserve Left Limit And Unique Jump
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.competingReserveLeftLimitAndUniqueJumpV1 {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (x : ℝ) (w : Ω)
    (hCad : ∀ i : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component i t w))
    (t : ℝ≥0) (ht : 0 < t) (i : Fin n)
    (hOthers : ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun s => C.component j s w) t = 0) :
    let Y := shifted C.total x
    let L := Function.leftLim (fun s => Y s w) t
    let Z := C.component i t w - Function.leftLim (fun s => C.component i s w) t
    IsLeftLimit Y t w L ∧ Y t w = L + Z := by sorry
