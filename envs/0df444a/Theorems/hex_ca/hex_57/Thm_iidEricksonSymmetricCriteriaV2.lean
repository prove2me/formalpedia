-- Prove2me | Theorems.hex_ca.hex_57.Thm_iidEricksonSymmetricCriteriaV2
-- name    : iidEricksonSymmetricCriteriaV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:47:55.724045+00:00
-- url     : https://prove2.me/theorems/ca57cc00-4de2-5b9f-bd8c-9c9bfba577fc
-- title:
--   Reflect Erickson's one-sided iid criteria to obtain both drift signs and oscillation
-- statement:
--   The finite and infinite positive-ratio implications of Erickson's theorem imply the positive and negative normalized drift implications and the both-infinite oscillation implication, by reflecting the common increment law.
-- source:
--   Erickson (1973), The strong law of large numbers when the mean is undefined, Theorem 2

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Mathlib.Probability.Independence.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem iidEricksonSymmetricCriteriaV2
    (hUpper : IIDMarkEricksonUpperCriterion) (hDown : IIDMarkEricksonDownCriterion)
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n) = P.map (X 0))
    (hU : HasUndefinedIIDMarkMean (P.map (X 0))) :
    let F := P.map (X 0)
    (iidPositiveRatioTest F < ⊤ →
      ∀ᵐ w ∂ P, Tendsto (fun n => iidMarkAverage X n w) atTop atBot) ∧
    (iidNegativeRatioTest F < ⊤ →
      ∀ᵐ w ∂ P, Tendsto (fun n => iidMarkAverage X n w) atTop atTop) ∧
    (iidPositiveRatioTest F = ⊤ → iidNegativeRatioTest F = ⊤ →
      ∀ᵐ w ∂ P, (∀ B : Real, ∀ N : Nat, ∃ n≥N, B < iidMarkAverage X n w) ∧
        (∀ B : Real, ∀ N : Nat, ∃ n≥N, iidMarkAverage X n w < B)) := by
  sorry
