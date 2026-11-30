-- Prove2me | Theorems.hex_5b.hex_45.Thm_FactorialHypergraph_card_discard_le
-- name    : FactorialHypergraph.card_discard_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:38.937789+00:00
-- url     : https://prove2.me/theorems/5b45c9be-2136-5c81-9998-4f1b521a6ba4
-- title:
--   Factorial Hypergraph: card discard le
-- statement:
--   **The discard step**, with the threshold constant `c` and the constant `κ` of the
--   prime-counting bound left as parameters: at most `(2κ/c)·N` indices are discarded.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L527-L563
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L527-L563

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_discard_le {N y : ℕ} {c kap : ℝ} (hc : 8 ≤ c) (hkap : 0 ≤ kap)
    (hlogN : 9 ≤ Real.log N) (hNy : N ≤ y)
    (hy : (y : ℝ) ≤ (N : ℝ) * Real.log N / c)
    (hpi : ((primesLE y).card : ℝ) ≤ kap * (y : ℝ) / Real.log y) :
    ((discardSet N y).card : ℝ) ≤ (2 * kap / c) * (N : ℝ) := by sorry
