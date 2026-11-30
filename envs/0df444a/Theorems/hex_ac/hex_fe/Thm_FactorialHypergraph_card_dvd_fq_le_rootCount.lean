-- Prove2me | Theorems.hex_ac.hex_fe.Thm_FactorialHypergraph_card_dvd_fq_le_rootCount
-- name    : FactorialHypergraph.card_dvd_fq_le_rootCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:30.903255+00:00
-- url     : https://prove2.me/theorems/acfeb794-0146-5268-a31c-0dbc042630e9
-- title:
--   Factorial Hypergraph: card dvd fq le root Count
-- statement:
--   The counting step of Lemma 3.2, in the sharp form with `ρ(p)`:
--   at most `(N/pᵃ + 1)·ρ(p)` indices `1 ≤ i ≤ N` satisfy `pᵃ ∣ f(i)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L190-L221
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L190-L221

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_dvd_fq_le_rootCount {p a : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (N : ℕ) (E : Finset ℕ) (hE : E ⊆ Finset.Icc 1 N) :
    (E.filter (fun i => p ^ a ∣ fq i)).card ≤ (N / p ^ a + 1) * rootCount p := by sorry
