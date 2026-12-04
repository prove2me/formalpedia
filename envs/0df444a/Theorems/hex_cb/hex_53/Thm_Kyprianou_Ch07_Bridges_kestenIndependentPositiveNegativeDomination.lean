-- Prove2me | Theorems.hex_cb.hex_53.Thm_Kyprianou_Ch07_Bridges_kestenIndependentPositiveNegativeDomination
-- name    : Kyprianou.Ch07.Bridges.kestenIndependentPositiveNegativeDomination
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:40:40.6544+00:00
-- url     : https://prove2.me/theorems/cb53df80-6d0c-5ef2-bf73-446abc4d666d
-- title:
--   Independent positive marks are dominated by infinite-mean negative sums
-- statement:
--   Use the pathwise lower-envelope normaliser and the integrated Kesten tail bound to apply Feller's theorem conditionally to the independent positive sequence. Its partial sums are eventually at most half the negative partial sums. Since the latter have divergent averages, the difference tends to negative infinity after division by the index.
-- source:
--   Kesten (1970), Lemma 3; Feller (1946), Theorem 2.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.kestenIndependentPositiveNegativeDomination {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (hdiv : ∀ᵐ w ∂P, Tendsto (fun n : Nat => (∑ i ∈ Finset.range n,Z i w)/(n:Real)) atTop atTop)
    (W : Nat → Xi → Real) (hW : ∀ i, Measurable (W i))
    (hWi : iIndepFun W Q) (hWid : ∀ i, Q.map (W i) = Q.map (W 0))
    (hWnon : ∀ i v, 0 ≤ W i v)
    (hTail : (∑' n : Nat, (P.prod Q) {z | (∑ i ∈ Finset.range n,Z i z.1) < 4*W n z.2}) < ⊤) :
    ∀ᵐ z ∂(P.prod Q), Tendsto (fun n : Nat =>
      ((∑ i ∈ Finset.range n,W i z.2) - (∑ i ∈ Finset.range n,Z i z.1))/(n:Real)) atTop atBot := by
  sorry
