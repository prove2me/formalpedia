-- Prove2me | Theorems.hex_64.hex_ff.Thm_Kyprianou_Ch06_Bridges_finiteMarkedPoissonRestriction
-- name    : Kyprianou.Ch06.Bridges.finiteMarkedPoissonRestriction
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:14:32.14065+00:00
-- url     : https://prove2.me/theorems/64fff28d-9fa2-58d3-b3e0-889dd7e67c34
-- title:
--   finiteMarkedPoissonRestriction
-- statement:
--   Restrict an actual extended-count marked point process to a finite-intensity measurable mark region. Almost sure finite counts allow the original Chapter 6 Nat-valued Lemma 6.18 interface on this restriction, while preserving arbitrary measurable mark sets and disjoint rectangle laws.
-- source:
--   Kyprianou (2006), Theorem 6.15 and Lemma 6.18

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteMarkedPoissonRestriction
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : Measure E)
    (Z : Ω → NNReal → Option E) (B : Set E)
    (hB : MeasurableSet B) (hBfin : n B < ⊤)
    (hFinite : ∀ᵐ w ∂P, ∀ t : NNReal,
      {u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B}.Finite)
    (hMeas : ∀ t : NNReal, ∀ A : Set E, MeasurableSet A → n A < ⊤ →
      Measurable (fun w => ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ A}).ncard))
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
