-- Prove2me | Theorems.hex_56.hex_30.Thm_FactorialHypergraph_AnalyticInputs_of_smallCofactorSieve
-- name    : FactorialHypergraph.AnalyticInputs.of_smallCofactorSieve
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:23:29.467968+00:00
-- url     : https://prove2.me/theorems/56301d35-9a8e-5a17-8075-0cf68dcaff86
-- title:
--   Analytic Inputs: of small Cofactor Sieve
-- statement:
--   **UNCONDITIONAL in (A1) and (A2).**  The bundle `AnalyticInputs` needs only the sieve
--   estimate (A3): the prime supply (A1) is proved in `PrimeSupply.lean` and the large
--   prime factor estimate (A2) is `largePrimeFactor_fortieth`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L116-L122
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A2Assembly.lean#L116-L122

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
set_option autoImplicit true
open FactorialHypergraph

theorem FactorialHypergraph.AnalyticInputs.of_smallCofactorSieve
    (h3 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)) :
    AnalyticInputs := by sorry
