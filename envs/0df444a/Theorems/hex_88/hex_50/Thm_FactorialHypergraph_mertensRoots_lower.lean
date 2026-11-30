-- Prove2me | Theorems.hex_88.hex_50.Thm_FactorialHypergraph_mertensRoots_lower
-- name    : FactorialHypergraph.mertensRoots_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:04.164133+00:00
-- url     : https://prove2.me/theorems/88508e29-c73e-5c11-9c8e-ad473d6bd363
-- title:
--   Factorial Hypergraph: mertens Roots lower
-- statement:
--   **The root-weighted Mertens lower bound.**
--   `log N - C ≤ ∑_{p ≤ N} ρ(p) log p / p`, with an absolute `C`; here `ρ = rootCount` is the
--   number of roots of `f(t) = t² + 3t + 1` modulo `p`, and `ρ(p) = 1 + χ₅(p)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L313-L331
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L313-L331

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.mertensRoots_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      Real.log N - C ≤ ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / p := by sorry
