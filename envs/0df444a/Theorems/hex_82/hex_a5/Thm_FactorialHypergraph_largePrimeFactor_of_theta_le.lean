-- Prove2me | Theorems.hex_82.hex_a5.Thm_FactorialHypergraph_largePrimeFactor_of_theta_le
-- name    : FactorialHypergraph.largePrimeFactor_of_theta_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:03.981161+00:00
-- url     : https://prove2.me/theorems/82a593b4-7a7d-5542-81d1-0683c48f3a9c
-- title:
--   Factorial Hypergraph: large Prime Factor of theta le
-- statement:
--   **CONDITIONAL on the Chebyshev-type bound `θ(x) ≤ c x` with some `c < 1.02`**: the
--   analytic input (A2).  This is the weakest hypothesis under which (A2) is currently
--   available.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L52-L56
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L52-L56

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.largePrimeFactor_of_theta_le {c : ℝ} (hc : c < 1.02)
    (hθ : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.theta x ≤ c * x) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) := by sorry
