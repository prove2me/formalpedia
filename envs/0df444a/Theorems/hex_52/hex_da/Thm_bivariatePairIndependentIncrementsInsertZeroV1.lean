-- Prove2me | Theorems.hex_52.hex_da.Thm_bivariatePairIndependentIncrementsInsertZeroV1
-- name    : bivariatePairIndependentIncrementsInsertZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:12:57.709101+00:00
-- url     : https://prove2.me/theorems/52da34fe-b8a4-5ba1-af1b-b6262006d6c0
-- title:
--   Inserting a zero bivariate increment preserves independence
-- statement:
--   Inserting one almost surely constant zero component into a finite independent family of real pairs preserves joint independence.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Definitions.hex_9a.hex_4d.Def_Kyprianou_Ch06_FinCompressionIndexHelpers
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem bivariatePairIndependentIncrementsInsertZeroV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (n : Nat) (f : Fin (n + 1) → Ω → (ℝ × ℝ))
    (g : Fin n → Ω → (ℝ × ℝ)) (k : Fin (n + 1))
    (hzero : f k = fun _ => 0)
    (hrel : ∀ j : Fin n, f (k.succAbove j) = g j)
    (hInd : ProbabilityTheory.iIndepFun g P) :
    ProbabilityTheory.iIndepFun f P := by sorry
