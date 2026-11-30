-- Prove2me | Theorems.hex_72.hex_30.Thm_FactorialHypergraph_mertensRoots_unconditional
-- name    : FactorialHypergraph.mertensRoots_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:48.401332+00:00
-- url     : https://prove2.me/theorems/7230382e-ff2d-53e6-8a7c-1c42d802a6a2
-- title:
--   Factorial Hypergraph: mertens Roots unconditional
-- statement:
--   **The field `LargePrimeInputs.mertensRoots`, verbatim, proved unconditionally.**
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensRoots.lean#L93-L162
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensRoots.lean#L93-L162

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mertensRoots_unconditional :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1)
        ≤ Real.log N + C := by sorry
