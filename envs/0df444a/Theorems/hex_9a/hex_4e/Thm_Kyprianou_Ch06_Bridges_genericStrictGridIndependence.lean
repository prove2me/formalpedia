-- Prove2me | Theorems.hex_9a.hex_4e.Thm_Kyprianou_Ch06_Bridges_genericStrictGridIndependence
-- name    : Kyprianou.Ch06.Bridges.genericStrictGridIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:51:58.741241+00:00
-- url     : https://prove2.me/theorems/9a4edf2f-eb6c-54ba-81ec-6d46e4d75992
-- title:
--   genericStrictGridIndependence
-- statement:
--   Generalise the existing remotely proved scalar Chapter 6 adapter to an arbitrary measurable codomain with the required algebraic or topological structure. This supports joint vector increments, not coordinatewise independence.
-- source:
--   Kyprianou (2006), Chapter 6, vector Lévy interface

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.genericStrictGridIndependence
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hprob : P Set.univ = 1)
    (hindep : ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
      StrictMono times →
      ∀ A : Fin n → Set E, (∀ i, MeasurableSet (A i)) →
        P {ω | ∀ i : Fin n,
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} =
        ∏ i : Fin n, P {ω |
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i})
    (n : Nat) (times : Fin (n + 1) → NNReal)
    (hstrict : StrictMono times) :
    ProbabilityTheory.iIndepFun
      (fun i : Fin n =>
        ProbabilityTheory.increment X (times i.castSucc) (times i.succ)) P := by
  sorry
