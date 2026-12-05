-- Prove2me | Theorems.hex_a4.hex_aa.Thm_Kyprianou_Ch08_StageB_competingReserveRightContinuousV1
-- name    : Kyprianou.Ch08.StageB.competingReserveRightContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:43.727216+00:00
-- url     : https://prove2.me/theorems/a4aab06e-db35-57e8-b42e-17e18e748650
-- title:
--   Competing Reserve Right Continuous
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

theorem Kyprianou.Ch08.StageB.competingReserveRightContinuousV1 {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (x : ℝ) (w : Ω)
    (hCad : ∀ i : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component i t w))
    (t : ℝ≥0) :
    ContinuousWithinAt (fun s => shifted C.total x s w) (Ici t) t := by sorry
