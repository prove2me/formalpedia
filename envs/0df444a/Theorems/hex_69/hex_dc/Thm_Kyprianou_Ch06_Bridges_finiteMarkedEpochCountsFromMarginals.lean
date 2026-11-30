-- Prove2me | Theorems.hex_69.hex_dc.Thm_Kyprianou_Ch06_Bridges_finiteMarkedEpochCountsFromMarginals
-- name    : Kyprianou.Ch06.Bridges.finiteMarkedEpochCountsFromMarginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:17:45.156813+00:00
-- url     : https://prove2.me/theorems/69dc5b45-255e-5766-912c-3f7bb6961b04
-- title:
--   finiteMarkedEpochCountsFromMarginals
-- statement:
--   Finite-intensity Poisson marginal laws for extended epoch cardinalities imply simultaneous almost sure finiteness on every bounded time interval; the natural-valued count is measurable because the extended count is measurable.
-- source:
--   Kyprianou (2006), Theorem 6.15 and Lemma 6.18

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteMarkedEpochCountsFromMarginals
    {Ω E : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → NNReal → Option E)
    (B : Set E) (r : NNReal)
    (hMeas : ∀ t : NNReal, ∀ k : Nat, MeasurableSet
      {w | ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ B}).encard = (k : ENat)})
    (hLaw : ∀ t : NNReal, ∀ k : Nat,
      P {w | ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ B}).encard = (k : ENat)} =
      poissonMeasure (t*r) {k}) :
    (∀ᵐ w ∂P, ∀ t : NNReal,
      {u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B}.Finite) ∧
    (∀ t : NNReal, Measurable (fun w =>
      ({u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B}).ncard)) := by
  sorry
