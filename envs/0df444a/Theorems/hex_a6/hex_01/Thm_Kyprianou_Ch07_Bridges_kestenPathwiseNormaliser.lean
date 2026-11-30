-- Prove2me | Theorems.hex_a6.hex_01.Thm_Kyprianou_Ch07_Bridges_kestenPathwiseNormaliser
-- name    : Kyprianou.Ch07.Bridges.kestenPathwiseNormaliser
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:36:00.994677+00:00
-- url     : https://prove2.me/theorems/a6019078-a764-5fe5-8744-3862057c8535
-- title:
--   Pathwise Kesten lower-envelope normaliser
-- statement:
--   The future infimum of the negative-sum averages is measurable and nondecreasing. Its maximum with one supplies a positive, superlinear normaliser which is eventually at most twice the current negative sum. An exceedance of this normaliser forces a future average below the corresponding threshold.
-- source:
--   Kesten (1970), Lemma 3 and Feller normalisation.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.kestenPathwiseNormaliser {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (hdiv : ∀ᵐ w ∂P, Tendsto (fun n : Nat => (∑ i ∈ Finset.range n,Z i w)/(n:Real)) atTop atTop) :
    let S := fun (n : Nat) (w : Omega) => ∑ i ∈ Finset.range n, Z i w
    let r := fun (n : Nat) (w : Omega) => ⨅ j : Nat, S (n+j) w / ((n+j:Nat):Real)
    let a := fun (n : Nat) (w : Omega) => ((n:Real)+1)*max 1 (r n w)
    (∀ n, Measurable (a n)) ∧ (∀ n w, 0 < a n w) ∧
    (∀ w, Monotone (fun n => a n w)) ∧
    (∀ w, Monotone (fun n => a n w/((n:Real)+1))) ∧
    (∀ᵐ w ∂P, Tendsto (fun n => a n w) atTop atTop ∧
      Tendsto (fun n => a n w/((n:Real)+1)) atTop atTop ∧
      ∀ᶠ n : Nat in atTop, a n w ≤ 2*S n w) ∧
    (∀ n w x, 0 < n → a n w < x →
      ∃ k : Nat, n ≤ k ∧ S k w/(k:Real) < x/(n:Real)) := by
  sorry
