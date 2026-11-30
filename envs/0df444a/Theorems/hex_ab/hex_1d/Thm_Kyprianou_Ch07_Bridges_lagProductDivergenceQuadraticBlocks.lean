-- Prove2me | Theorems.hex_ab.hex_1d.Thm_Kyprianou_Ch07_Bridges_lagProductDivergenceQuadraticBlocks
-- name    : Kyprianou.Ch07.Bridges.lagProductDivergenceQuadraticBlocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:20:26.299134+00:00
-- url     : https://prove2.me/theorems/ab1dea89-c989-5c2e-b96b-8970602d79ab
-- title:
--   Lag product intersection bounds imply quadratic divergent blocks
-- statement:
--   Split the ordered intersection sum into its diagonal and two symmetric upper-triangular sums. The lag product bound makes each upper row at most its own event probability times the full prefix probability sum. Divergence permits choosing a block whose sum exceeds the preceding prefix sum and one, so the total is at most five times the squared block sum.
-- source:
--   Erickson (1973), Lemma 2, equation (4.16).

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.lagProductDivergenceQuadraticBlocks {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (E : Nat → Set Omega)
    (hLag : ∀ i j : Nat, i<j → P (E i∩E j)≤P (E i)*P (E (j-i-1)))
    (hInf : (∑' n,P (E n))=⊤) :
    ∀ N : Nat, ∃ M : Nat, N≤M ∧
      0 < (∑ i ∈ Finset.Icc N M,P (E i)) ∧
      (∑ i ∈ Finset.Icc N M,∑ j ∈ Finset.Icc N M,P (E i∩E j)) ≤
        5*(∑ i ∈ Finset.Icc N M,P (E i))^2 := by
  sorry
