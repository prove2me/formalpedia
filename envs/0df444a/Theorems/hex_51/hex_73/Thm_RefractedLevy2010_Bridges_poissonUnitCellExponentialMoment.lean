-- Prove2me | Theorems.hex_51.hex_73.Thm_RefractedLevy2010_Bridges_poissonUnitCellExponentialMoment
-- name    : RefractedLevy2010.Bridges.poissonUnitCellExponentialMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:38:21.940919+00:00
-- url     : https://prove2.me/theorems/517365a0-7763-5dac-953e-39e35a2c7aa7
-- title:
--   Exact exponential moment of each unit Poisson cell
-- statement:
--   Exact exponential moment of each unit Poisson cell.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonUnitCellExponentialMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1) (k : ℕ) :
    let C (ω : Ω) := N ω ((k:ℝ)+1)-N ω k
    Integrable (fun ω => Real.exp (C ω)) P ∧
    (∫ ω,Real.exp (C ω) ∂P) = Real.exp (Real.exp 1-1)  := by sorry
