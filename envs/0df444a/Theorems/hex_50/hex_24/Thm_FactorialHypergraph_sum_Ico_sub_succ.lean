-- Prove2me | Theorems.hex_50.hex_24.Thm_FactorialHypergraph_sum_Ico_sub_succ
-- name    : FactorialHypergraph.sum_Ico_sub_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:07:18.042046+00:00
-- url     : https://prove2.me/theorems/5024bb8a-7259-43bf-8432-a6f039fd4a3c
-- title:
--   Factorial Hypergraph: sum Ico sub succ
-- statement:
--   Telescoping sum.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L157-L161
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensAux.lean#L157-L161

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by sorry
