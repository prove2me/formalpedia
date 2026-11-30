-- Prove2me | Theorems.hex_ae.hex_66.Thm_Kyprianou_Ch07_Bridges_kestenIndependentPositiveNegativeDominationNested
-- name    : Kyprianou.Ch07.Bridges.kestenIndependentPositiveNegativeDominationNested
-- status  : Open
-- author  : @WillR
-- created : 2026-11-30T12:50:42.779767+00:00
-- url     : https://prove2.me/theorems/ae66c6f9-e049-5b49-adc5-720605cba70d
-- title:
--   Conditional Feller domination of independent positive sums by negative partial sums
-- statement:
--   For almost every negative path, apply Feller's nonnegative IID strong law to the independent positive sequence with a pathwise normaliser. The normaliser grows superlinearly, while remaining eventually bounded by twice the negative partial sum. The positive partial sums are therefore eventually at most half the negative sums, forcing the signed difference divided by n to tend to negative infinity.
-- source:
--   Kesten (1970), Lemma 3; Feller (1946), Theorem 2.

import Theorems.hex_dc.hex_ba.Thm_Kyprianou_Ch07_Bridges_fellerNonnegativeIIDNormalisedStrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.kestenIndependentPositiveNegativeDominationNested  {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (hdiv : ∀ᵐ w ∂P, Tendsto (fun n : Nat => (∑ i ∈ Finset.range n,Z i w)/(n:Real)) atTop atTop)
    (W : Nat → Xi → Real) (hW : ∀ i, Measurable (W i))
    (hWi : iIndepFun W Q) (hWid : ∀ i, Q.map (W i) = Q.map (W 0))
    (hWnon : ∀ i v, 0 ≤ W i v)
    (a : Nat → Omega → Real) (haPos : ∀ n w, 0 < a n w)
    (haMono : ∀ w, Monotone (fun n => a n w))
    (hrMono : ∀ w, Monotone (fun n => a n w/((n:Real)+1)))
    (haLimit : ∀ᵐ w ∂P, Tendsto (fun n => a n w) atTop atTop ∧
      Tendsto (fun n => a n w/((n:Real)+1)) atTop atTop ∧
      ∀ᶠ n : Nat in atTop, a n w ≤ 2*(∑ i ∈ Finset.range n,Z i w))
    (hcond : ∀ᵐ w ∂P, (∑' n : Nat,Q {v | a n w < W n v}) < ⊤) :
    ∀ᵐ w ∂P, ∀ᵐ v ∂Q, Tendsto (fun n : Nat =>
      ((∑ i ∈ Finset.range n,W i v) - (∑ i ∈ Finset.range n,Z i w))/(n:Real)) atTop atBot := by
  sorry
