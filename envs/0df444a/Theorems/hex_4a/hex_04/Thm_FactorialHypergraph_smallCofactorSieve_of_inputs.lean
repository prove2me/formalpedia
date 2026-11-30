-- Prove2me | Theorems.hex_4a.hex_04.Thm_FactorialHypergraph_smallCofactorSieve_of_inputs
-- name    : FactorialHypergraph.smallCofactorSieve_of_inputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:16:56.702328+00:00
-- url     : https://prove2.me/theorems/4a04e24c-f0f9-5f54-a634-490d2e86633d
-- title:
--   Factorial Hypergraph: small Cofactor Sieve of inputs
-- statement:
--   The Factorial Hypergraph construction uses the small Cofactor Sieve of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Main.lean#L85-L249
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Main.lean#L85-L249

import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.smallCofactorSieve_of_inputs (hs : UpperBoundSieveDimOne) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2) := by sorry
