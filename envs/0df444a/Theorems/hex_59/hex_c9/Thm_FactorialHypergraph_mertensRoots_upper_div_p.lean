-- Prove2me | Theorems.hex_59.hex_c9.Thm_FactorialHypergraph_mertensRoots_upper_div_p
-- name    : FactorialHypergraph.mertensRoots_upper_div_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:09.084132+00:00
-- url     : https://prove2.me/theorems/59c9a25c-4a15-5f06-9d2d-400ea49adb56
-- title:
--   Factorial Hypergraph: mertens Roots upper div p
-- statement:
--   The root-weighted Mertens **upper** bound in the `1/p` normalisation (a weakening of
--   `mertensRoots_unconditional`, which is stated with `1/(p-1)`).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L335-L345
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L335-L345

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mertensRoots_upper_div_p :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / p ≤ Real.log N + C := by sorry
