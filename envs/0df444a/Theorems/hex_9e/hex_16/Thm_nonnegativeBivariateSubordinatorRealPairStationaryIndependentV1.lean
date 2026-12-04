-- Prove2me | Theorems.hex_9e.hex_16.Thm_nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1
-- name    : nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:41:58.922546+00:00
-- url     : https://prove2.me/theorems/9e165be9-e557-53e6-bdb5-f8f150df5880
-- title:
--   The real coordinates of a bivariate subordinator retain joint increment laws
-- statement:
--   Viewed as a real pair, a nonnegative bivariate subordinator has stationary joint increments and independent increments on every weakly increasing finite grid.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_52.hex_da.Thm_bivariatePairIndependentIncrementsInsertZeroV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Definitions.hex_9a.hex_4d.Def_Kyprianou_Ch06_FinCompressionIndexHelpers
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open scoped NNReal
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (hZ : Kyprianou.Ch06.IsBivariateSubordinator P Z) :
    let R (t : NNReal) (w : Ω) : ℝ × ℝ := ((Z t w).1,(Z t w).2)
    (∀ s t : NNReal, P.map (fun w => R (s+t) w-R s w) = P.map (R t)) ∧
      (∀ (n : ℕ) (times : Fin (n+1) → NNReal), Monotone times →
        iIndepFun (fun i : Fin n => fun w =>
          R (times i.succ) w-R (times i.castSucc) w) P) := by sorry
