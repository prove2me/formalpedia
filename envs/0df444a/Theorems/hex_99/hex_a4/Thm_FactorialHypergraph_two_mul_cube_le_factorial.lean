-- Prove2me | Theorems.hex_99.hex_a4.Thm_FactorialHypergraph_two_mul_cube_le_factorial
-- name    : FactorialHypergraph.two_mul_cube_le_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:53.161861+00:00
-- url     : https://prove2.me/theorems/99a4fe2a-08b4-5f93-8a76-3a5de7b51a13
-- title:
--   Factorial Hypergraph: two mul cube le factorial
-- statement:
--   `2 L³ ≤ L!` for `L ≥ 8`; used to check that the primes selected by the construction
--   are smaller than `L!`, as required by the definition of a rainbow edge cover.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L62-L74
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L62-L74

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.two_mul_cube_le_factorial {L : ℕ} (hL : 8 ≤ L) : 2 * L ^ 3 ≤ L.factorial := by sorry
