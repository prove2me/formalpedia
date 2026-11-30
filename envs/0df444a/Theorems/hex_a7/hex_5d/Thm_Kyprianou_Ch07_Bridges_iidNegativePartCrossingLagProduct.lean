-- Prove2me | Theorems.hex_a7.hex_5d.Thm_Kyprianou_Ch07_Bridges_iidNegativePartCrossingLagProduct
-- name    : Kyprianou.Ch07.Bridges.iidNegativePartCrossingLagProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:56:53.964506+00:00
-- url     : https://prove2.me/theorems/a75dbc43-3c2f-5121-9aef-8cdd0b8587db
-- title:
--   IID negative-part renewal crossings satisfy the lag product inequality
-- statement:
--   A crossing at a later index implies a crossing after removing the nonnegative negative-part contributions through the earlier index. The earlier event and this shortened future-block event depend on disjoint IID coordinates, so are independent. The shifted block has the original law by the infinite product law of an IID sequence. This proves the lag product inequality.
-- source:
--   Erickson (1973), Lemma 2, equation (4.16).

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.iidNegativePartCrossingLagProduct {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (c : Real) (hc : 0<c) :
    let E (n : Nat) : Set Omega := {w | 0<X n w ∧
      (∑ k ∈ Finset.range n,max 0 (-X k w)) ≤ X n w/c}
    (∀ n, MeasurableSet (E n)) ∧
    (∀ i j : Nat,i < j → P (E i∩E j)≤P (E i)*P (E (j-i-1))) := by
  sorry
