-- Prove2me | Theorems.hex_4d.hex_63.Thm_FactorialHypergraph_largePrimeFactor_of_estimates
-- name    : FactorialHypergraph.largePrimeFactor_of_estimates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:39:28.587164+00:00
-- url     : https://prove2.me/theorems/4d63e813-4225-5354-a2ca-5ec2cf16e1af
-- title:
--   Factorial Hypergraph: large Prime Factor of estimates
-- statement:
--   **The proof of Lemma 3.2, with all constants left as parameters.**
--
--   From
--   * the Mertens-type estimate weighted by the root counts of `f`,
--   * an upper bound `π(y) ≤ κ y / log y` valid for large `y`, with `1 ≤ κ ≤ 2`,
--   * a threshold constant `c ∈ [8, 1000]` satisfying the bookkeeping inequality
--     `2κ/c ≤ 0.27`,
--
--   one gets `#{1 ≤ i ≤ N : P⁺(f(i)) > i log i / c} ≥ N/5` for all large `N`.
--
--   The three excluded families of indices contribute `0.01 N` (small indices), `0.52 N`
--   (smooth indices) and `(2κ/c) N ≤ 0.27 N` (the discard step), and
--   `1 - 0.01 - 0.52 - 0.27 = 0.2`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L613-L705
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L613-L705

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.largePrimeFactor_of_estimates {c kap : ℝ} (hc : 8 ≤ c) (hc' : c ≤ 1000)
    (hkap1 : 1 ≤ kap) (hkap2 : kap ≤ 2) (hnum : 2 * kap / c ≤ 0.27)
    (hmert : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1) ≤ Real.log N + C)
    (hpicount : ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ kap * (y : ℝ) / Real.log y) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSetC c N).card : ℝ) := by sorry
