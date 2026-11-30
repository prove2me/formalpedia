-- Prove2me | Theorems.hex_c6.hex_28.Thm_FactorialHypergraph_card_goodSet_ge
-- name    : FactorialHypergraph.card_goodSet_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:22.981928+00:00
-- url     : https://prove2.me/theorems/c628d67d-2855-4c90-b02a-4cc8ca136f7b
-- title:
--   Factorial Hypergraph: card good Set ge
-- statement:
--   Every arithmetic progression of modulus `P = M(C)·W` inside `(2·L!, (L+1)!]` supplies
--   `m` distinct elements of `goodSet L`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L166-L187
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L166-L187

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}

theorem FactorialHypergraph.card_goodSet_ge (hL : 3 ≤ L) (C : RainbowCover L) (m : ℕ)
    (hm : 2 * L.factorial + 2 * (C.modulus * primorial L)
        + m * (C.modulus * primorial L) ≤ (L + 1).factorial) :
    m ≤ (goodSet L).card := by sorry
