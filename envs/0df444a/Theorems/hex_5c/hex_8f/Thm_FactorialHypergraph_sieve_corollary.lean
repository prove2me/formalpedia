-- Prove2me | Theorems.hex_5c.hex_8f.Thm_FactorialHypergraph_sieve_corollary
-- name    : FactorialHypergraph.sieve_corollary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:24:33.055807+00:00
-- url     : https://prove2.me/theorems/5c8f86e3-60b0-53af-becd-98567238d737
-- title:
--   Factorial Hypergraph: sieve corollary
-- statement:
--   CONDITIONAL (on `AnalyticInputs`).  The corollary of the sieve estimate used in the
--   construction of the low-weight cover: for some fixed `α₀ ∈ (0, 1/2]` the exceptional set
--   `E_{α₀}(L)` has at most `L/500` elements once `L` is large.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L148-L245
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean#L148-L245

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sieve_corollary (h : AnalyticInputs) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 / 2 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ((smallCofactorSet α₀ L).card : ℝ) ≤ (L : ℝ) / 500 := by sorry
