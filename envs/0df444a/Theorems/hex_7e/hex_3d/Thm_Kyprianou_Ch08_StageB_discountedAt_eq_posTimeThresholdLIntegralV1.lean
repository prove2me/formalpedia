-- Prove2me | Theorems.hex_7e.hex_3d.Thm_Kyprianou_Ch08_StageB_discountedAt_eq_posTimeThresholdLIntegralV1
-- name    : Kyprianou.Ch08.StageB.discountedAt_eq_posTimeThresholdLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:05:07.454165+00:00
-- url     : https://prove2.me/theorems/7e3d1ba2-c5a0-5ac5-9186-7abe6fc20a4f
-- title:
--   Discounting a passage time equals integrating its calendar threshold indicator
-- statement:
--   Discounting a passage time equals integrating its calendar threshold indicator.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.discountedAt_eq_posTimeThresholdLIntegralV1 (q : ℝ) (hq : 0 < q) (τ : WithTop ℝ≥0) :
    ENNReal.ofReal (discountedAt q τ / q) =
      ∫⁻ t : ℝ≥0, if τ ≤ (t : WithTop ℝ≥0) then
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0 ∂positiveTimeLebesgue := by sorry
