-- Prove2me | Theorems.hex_bb.hex_07.Thm_Kyprianou_Ch07_Bridges_dependentBorelCantelliUniformQuadraticBlocks
-- name    : Kyprianou.Ch07.Bridges.dependentBorelCantelliUniformQuadraticBlocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:17:44.166248+00:00
-- url     : https://prove2.me/theorems/bb07e764-a6e5-5457-848c-1d88c1f06a77
-- title:
--   Uniform quadratic block bounds imply positive probability of infinitely many events
-- statement:
--   For each tail choose a finite block with positive expected count and the prescribed quadratic second-moment bound. Its positive-count event is contained in the full tail union. The positive-probability second-moment lemma gives a common lower bound for every tail union. Continuity of probability from above yields the same lower bound for their intersection.
-- source:
--   Erickson (1973), dependent Borel–Cantelli argument.

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.dependentBorelCantelliUniformQuadraticBlocks {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (E : Nat → Set Omega) (hm : ∀ n, MeasurableSet (E n))
    (C : ENNReal) (hC : 0<C) (hCf : C<⊤)
    (hBlock : ∀ N : Nat, ∃ M : Nat, N≤M ∧
      0 < (∑ i ∈ Finset.Icc N M,P (E i)) ∧
      (∑ i ∈ Finset.Icc N M,∑ j ∈ Finset.Icc N M,P (E i∩E j)) ≤
        C*(∑ i ∈ Finset.Icc N M,P (E i))^2) :
    (1/4:ENNReal)/C ≤ P {w | ∀ N : Nat, ∃ n≥N,w∈E n} := by
  sorry
