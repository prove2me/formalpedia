-- Prove2me | Theorems.hex_56.hex_62.Thm_FactorialHypergraph_card_smoothSet_le
-- name    : FactorialHypergraph.card_smoothSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:55:35.010614+00:00
-- url     : https://prove2.me/theorems/5662b733-c53d-496a-9b7a-6e8b532134d1
-- title:
--   Factorial Hypergraph: card smooth Set le
-- statement:
--   Comparing the two bounds: the smooth set has at most `0.52 N` elements.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L489-L516
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L489-L516

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_smoothSet_le {C₃ : ℝ} {N : ℕ} (hC₃ : 0 ≤ C₃) (hN : 2 ≤ N)
    (hlogbig : 50 * C₃ + 20000 ≤ Real.log N)
    (hupper : ∑ i ∈ smoothSet N, Real.log (fq i) ≤ (N : ℝ) * Real.log N + C₃ * N) :
    ((smoothSet N).card : ℝ) ≤ 0.52 * (N : ℝ) := by sorry
