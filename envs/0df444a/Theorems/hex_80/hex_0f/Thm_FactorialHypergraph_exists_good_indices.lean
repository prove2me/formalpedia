-- Prove2me | Theorems.hex_80.hex_0f.Thm_FactorialHypergraph_exists_good_indices
-- name    : FactorialHypergraph.exists_good_indices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:30.908312+00:00
-- url     : https://prove2.me/theorems/800f0693-2fdf-4554-955d-982021a90745
-- title:
--   Factorial Hypergraph: exists good indices
-- statement:
--   CONDITIONAL.  Combining the large-prime-factor input (A2) with the sieve corollary,
--   at least `9L/100` indices `i` with `2 ≤ i ≤ L - 2` carry a prime `q i ∣ f(i)` with
--   `L < q i < 2 L^{2-α₀}`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L32-L169
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L32-L169

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.exists_good_indices (h : AnalyticInputs) {α₀ : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1 / 2)
    (hsieve : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ((smallCofactorSet α₀ L).card : ℝ) ≤ (L : ℝ) / 500) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ (S : Finset ℕ) (q : ℕ → ℕ),
      9 * (L : ℝ) / 100 ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, 2 ≤ i ∧ i + 2 ≤ L ∧ (q i).Prime ∧ q i ∣ fq i ∧ L < q i ∧
        (q i : ℝ) < 2 * (L : ℝ) ^ (2 - α₀) := by sorry
