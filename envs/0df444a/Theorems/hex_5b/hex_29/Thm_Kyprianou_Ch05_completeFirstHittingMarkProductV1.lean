-- Prove2me | Theorems.hex_5b.hex_29.Thm_Kyprianou_Ch05_completeFirstHittingMarkProductV1
-- name    : Kyprianou.Ch05.completeFirstHittingMarkProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:55:20.500443+00:00
-- url     : https://prove2.me/theorems/5b29f9a4-74c1-46ed-94ef-7fc2072c735c
-- title:
--   completeFirstHittingMarkProductV1
-- statement:
--   The Chapter 3 completed natural filtration and open hitting stopping-time theorem permit the stopped-time/state and future-path product law at a finite first passage.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.completeFirstHittingMarkProductV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P)
    (x : ℝ) (hfin : ∀ᵐ w ∂P, Kyprianou.Ch03.firstHittingTime Y (Ioi x) w ≠ ⊤) :
    let tau := Kyprianou.Ch03.firstHittingTime Y (Ioi x)
    let r := fun w => (tau w).untopD 0
    let I := fun w => (r w,Y (r w) w)
    let V := fun w u => Y (r w+u) w-Y (r w) w
    P.map (fun w => (I w,V w)) = (P.map I).prod (P.map (fun w u => Y u w)) := by sorry
