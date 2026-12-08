-- Prove2me | Theorems.hex_d6.hex_40.Thm_Prove2MeCyclicEventDeterminant_event_factorization
-- name    : Prove2MeCyclicEventDeterminant.event_factorization
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:35:39.423742+00:00
-- url     : https://prove2.me/theorems/d6400b92-3d8f-52a2-b35b-6e18203d0635
-- title:
--   All rows, surjections and subset tuples in Conjecture 28
-- statement:
--   For k≥2 and 1≤r<k, every surjection f from nonroot vertices to subset labels, every set D of modified nonroot rows, and all integer weights xᵢ, the weighted sum of the cyclic event determinants equals F(x)^(r−1) times the product of xᵢ over D times the product of 1+xᵢ over all other nonroot indices, with F(x)=∏(1+xᵢ)−∏xᵢ. [Original source](https://doi.org/10.37236/4954) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/bernardi-morales-delta/EVENT_PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/BernardiMorales.lean)
-- source:
--   Bernardi and Morales, Some probabilistic trees with algebraic roots, Conjecture 28, https://doi.org/10.37236/4954

import Definitions.hex_39.hex_89.Def_Prove2MeCyclicEventDeterminant

open Prove2MeCyclicEventDeterminant

open scoped BigOperators

theorem Prove2MeCyclicEventDeterminant.event_factorization (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (f : Fin (k-1) → Fin r) (hf : Function.Surjective f) (D : Finset (Fin (k-1)))
    (x : Fin k → ℤ) :
    totalWeight f D x =
      subsetFactor x^(r-1) * (∏ i ∈ D, x (lift i)) *
        (∏ i ∈ Finset.univ.filter (fun i => i ∉ D), (1+x (lift i))) := by sorry
