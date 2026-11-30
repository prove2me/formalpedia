-- Prove2me | Theorems.hex_c7.hex_91.Thm_Kyprianou_Ch06_Bridges_finiteMarkedPoissonRestrictionFromRectangleLaw
-- name    : Kyprianou.Ch06.Bridges.finiteMarkedPoissonRestrictionFromRectangleLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:18:50.665153+00:00
-- url     : https://prove2.me/theorems/c791db91-8958-5645-8335-fbee437307b1
-- title:
--   finiteMarkedPoissonRestrictionFromRectangleLaw
-- statement:
--   The extended-count finite-intensity rectangle laws and measurable count fibres alone suffice to recover the original Nat-valued Chapter 6 marked Poisson model on any finite-intensity measurable restriction. No separate simultaneous finiteness or natural-count measurability assumption is needed.
-- source:
--   Kyprianou (2006), Theorem 6.15 and Lemma 6.18

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteMarkedPoissonRestrictionFromRectangleLaw
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : Measure E)
    (Z : Ω → NNReal → Option E) (B : Set E)
    (hB : MeasurableSet B) (hBfin : n B < ⊤)
    (hMeas : ∀ t : NNReal, ∀ A : Set E, MeasurableSet A → n A < ⊤ →
      ∀ k : Nat, MeasurableSet {w | ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ A}).encard = (k : ENat)})
    (hRect : ∀ (k : Nat) (start stop : Fin k → NNReal)
      (A : Fin k → Set E) (counts : Fin k → Nat),
      (∀ i, start i ≤ stop i ∧ MeasurableSet (A i) ∧ n (A i) < ⊤) →
      (∀ i j : Fin k, i ≠ j → stop i ≤ start j ∨ stop j ≤ start i ∨
        Disjoint (A i) (A j)) →
      P {w | ∀ i : Fin k, ({u : NNReal | start i < u ∧ u ≤ stop i ∧
        ∃ e, Z w u = some e ∧ e ∈ A i}).encard = (counts i : ENat)} =
      ∏ i : Fin k, poissonMeasure ((stop i-start i)*(n (A i)).toNNReal) {counts i}) :
    Kyprianou.Ch06.IsMarkedPoissonPointProcess P (n.restrict B)
      (fun w t A => ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ A ∩ B}).ncard) := by
  sorry
