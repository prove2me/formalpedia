-- Prove2me | Theorems.hex_66.hex_bc.Thm_FactorialHypergraph_T_eq_sum
-- name    : FactorialHypergraph.T_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:17.497239+00:00
-- url     : https://prove2.me/theorems/66bc2db2-f1f8-5f4f-8361-b7664226db1a
-- title:
--   Factorial Hypergraph: T eq sum
-- statement:
--   The divisor identity `T N = ∑_{d ≤ N} (χ₅(d) Λ(d)/d) · S(N/d)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L186-L217
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensCharacter.lean#L186-L217

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.T_eq_sum (N : ℕ) :
    T N = ∑ d ∈ Finset.Icc 1 N,
      (chi5 d * ArithmeticFunction.vonMangoldt d / d) * S (N / d) := by sorry
