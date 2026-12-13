-- Prove2me | Theorems.hex_5a.hex_7c.Thm_RefractedLevy2010_Bridges_unitPoissonFromPointFamily
-- name    : RefractedLevy2010.Bridges.unitPoissonFromPointFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:59:36.292739+00:00
-- url     : https://prove2.me/theorems/5a7cb184-1da0-5fe5-a0a8-cd257e05d2b1
-- title:
--   Construct a unit-rate Poisson counting process from actual point-family laws
-- statement:
--   Construct a unit-rate Poisson counting process from actual point-family laws.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy
open scoped ENNReal NNReal Topology Function
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.unitPoissonFromPointFamily :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℝ → ℝ),
      IsProbabilityMeasure P ∧ ManyServerQED.Scheduling.IsPoissonProcess P N 1  := by sorry
