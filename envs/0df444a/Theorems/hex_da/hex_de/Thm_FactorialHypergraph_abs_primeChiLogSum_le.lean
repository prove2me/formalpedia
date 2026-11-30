-- Prove2me | Theorems.hex_da.hex_de.Thm_FactorialHypergraph_abs_primeChiLogSum_le
-- name    : FactorialHypergraph.abs_primeChiLogSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:26.584809+00:00
-- url     : https://prove2.me/theorems/dade923c-8bea-4c83-980c-7aeae8231c93
-- title:
--   Factorial Hypergraph: abs prime Chi Log Sum le
-- statement:
--   **Mertens' theorem for `χ₅`, prime form.**  `∑_{p ≤ N} χ₅(p) log p/p = O(1)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L246-L273
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensSecond.lean#L246-L273

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem FactorialHypergraph.abs_primeChiLogSum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |primeChiLogSum N| ≤ C := by sorry
