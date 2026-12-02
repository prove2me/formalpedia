-- Prove2me | Theorems.hex_51.hex_b8.Thm_OAI_Geometry_Hirsch_main
-- name    : OAI.Geometry.Hirsch.main
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T19:48:22.633676+00:00
-- url     : https://prove2.me/theorems/51b8a334-fe56-5dbe-aca7-651163538df6
-- title:
--   Theorem 1.1, extreme vertices — the minimizing and maximizing vertices are superpolynomially far apart
-- statement:
--   OpenAI, p. 1: “For each positive integer-valued $s(n) = n^{o(1)}$ there is a family of bounded simple rational polytopes $P_n$, one for every sufficiently large $n$, with exactly $n$ facets, dimension $n^{o(1)}$, and $s(n)$-move diameter $n^{\omega(1)}$.”
--
--   The statement: let $s : \mathbb{N} \to \mathbb{N}$ (`moves`) be positive at every $n$ and `Subpolynomial`. Then there is a sequence of pairs of a rational polytope $P_n$ and an objective $x_n$ with its chosen minimizing and maximizing vertices (`Example`) such that:
--
--   1. for all sufficiently large $n$, $P_n$ is simple, its edge graph is connected, and it has exactly $n$ facets;
--   2. the dimensions of the $P_n$ form a `Subpolynomial` sequence;
--   3. the $s(n)$-move distance from the chosen maximizing vertex to the chosen minimizing vertex is a `Superpolynomial` sequence;
--   4. for all $0 < \alpha < 1$ and every real $e$, for all sufficiently large $n$, any two vertices of $P_n$ whose objective gap is at least $n^{-\alpha}$ are at $s(n)$-move distance at least $n^{e}$.
--
--   *Formalization note.* This is the form of Theorem 1.1 in OpenAI's Lean in which the superpolynomial lower bound is stated for the distance between the objective's two chosen extreme vertices in place of the diameter; the $s(n)$-move diameter is not named here ([`OAI.Geometry.Hirsch.theorem_1_1`](https://prove2.me/theorems/a117e2a5-5bc3-5e02-8e41-f3e9cce2d3f0) states it). The paper's minimum over the pairs with objective gap at least $n^{-\alpha}$ is likewise not formed as a number: clause 4 bounds from below the distance of every such pair. Distances between vertices that no walk joins are $0$ by Mathlib's convention; the statement asserts that the edge graph of $P_n$ is connected.
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf, p. 1, Theorem 1.1 (extreme-vertex form); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean (result family 380), Apache License 2.0

import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes

open Set Filter Module

namespace OAI.Geometry.Hirsch

theorem main :
  ∀ moves : ℕ → ℕ, (∀ n, 0 < moves n) → Subpolynomial moves →
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple poly.body ∧ (graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (family n).poly.dist (moves n)
        (family n).obj.high (family n).obj.low) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := by
  sorry

end OAI.Geometry.Hirsch
