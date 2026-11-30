-- Prove2me | Theorems.hex_6e.hex_34.Thm_Kyprianou_Ch05_WorkerF_positiveDeficitIntegrable
-- name    : Kyprianou.Ch05.WorkerF.positiveDeficitIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:46:03.954899+00:00
-- url     : https://prove2.me/theorems/6e34663a-d456-53c6-82d2-4851522707b5
-- title:
--   positiveDeficitIntegrable
-- statement:
--   The exponential deficit on positive jumps is bounded by max(1,b) times min(1,z), which is integrable by the Levy measure condition.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.positiveDeficitIntegrable
    (Pi : Measure ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hmin : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤) :
    IntegrableOn (fun z : ℝ => 1 - Real.exp (-b*z)) (Ioi 0) Pi := by
  sorry
