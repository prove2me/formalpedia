-- Prove2me | Theorems.hex_a1.hex_00.Thm_TuzaBelowEightThirds_TuzaEndToEnd_eight_mul_tau_le_of_sum_rules
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.eight_mul_tau_le_of_sum_rules
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:34.045705+00:00
-- url     : https://prove2.me/theorems/a100b822-d4d0-5044-87d5-53bc36c5f28b
-- title:
--   Exact Finite Averaging Bound for Two-Coloring Cover Rules ($8\tau(G) \le W$)
-- statement:
--   Let $G$ be a simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency), let `rules : List (ColorRule V)` be a finite list of two-coloring edge-selection rules, and let $W \in \mathbb{N}$. Assume that for every vertex two-coloring $c : V \to \mathrm{Bool}$, the set `firedEdges rules c` is a triangle cover of $G$, and that the total firing count summed over all rules satisfies
--
--   $$8 \sum_{r \in \mathrm{rules}} \mathrm{ruleCount}(r) \le W \cdot 2^{|V|}.$$
--
--   Then the triangle covering number satisfies
--
--   $$8\,\tau(G) \le W.$$
--
--   This theorem provides the exact finite-combinatorial form of the probabilistic method (linearity of expectation over uniform random vertex two-colorings, scaled by $8 \cdot 2^{|V|}$) without requiring rule independence or measure-theoretic probability.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3 / TuzaCore.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem TuzaBelowEightThirds.TuzaEndToEnd.eight_mul_tau_le_of_sum_rules {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rules : List (ColorRule V)) (W : ℕ)
    (hcov : ∀ c : V → Bool, IsTriangleCover G (firedEdges rules c))
    (hW : 8 * (rules.map ruleCount).sum ≤ W * 2 ^ Fintype.card V) :
    8 * tau G ≤ W := by sorry
