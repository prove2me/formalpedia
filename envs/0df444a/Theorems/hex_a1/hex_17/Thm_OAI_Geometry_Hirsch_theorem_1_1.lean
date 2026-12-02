-- Prove2me | Theorems.hex_a1.hex_17.Thm_OAI_Geometry_Hirsch_theorem_1_1
-- name    : OAI.Geometry.Hirsch.theorem_1_1
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T19:49:21.841907+00:00
-- url     : https://prove2.me/theorems/a117e2a5-5bc3-5e02-8e41-f3e9cce2d3f0
-- title:
--   Theorem 1.1 — superpolynomial move diameter for bounded simple rational polytopes
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1** (Superpolynomial diameter). For each positive integer-valued $s(n) = n^{o(1)}$ there is a family of bounded simple rational polytopes $P_n$, one for every sufficiently large $n$, with exactly $n$ facets, dimension $n^{o(1)}$, and $s(n)$-move diameter $n^{\omega(1)}$. Moreover, there is a linear functional $x$ on each $P_n$, of positive range $\Delta x = \max_{P_n} x - \min_{P_n} x$, such that for every fixed $0 < \alpha < 1$, $$\min_{\substack{v,w \text{ vertices of } P_n \\ |x(v)-x(w)| \ge n^{-\alpha}\Delta x}} \mathrm{dist}_{s(n)}(v, w) = n^{\omega(1)}.$$”
--
--   The statement: let $s : \mathbb{N} \to \mathbb{N}$ (`moves`) be positive at every $n$ and `Subpolynomial`. Then there is a sequence, indexed by all $n \in \mathbb{N}$, of pairs of a rational polytope $P_n$ and an objective $x_n$ on it (`Example`) such that:
--
--   1. for all sufficiently large $n$, $P_n$ is simple, its edge graph (the $1$-move graph) is connected, and it has exactly $n$ facets;
--   2. the sequence of dimensions of the $P_n$ is `Subpolynomial`;
--   3. the sequence of diameters of the $s(n)$-move graphs of the $P_n$ is `Superpolynomial`;
--   4. for all real $\alpha$ with $0 < \alpha < 1$ and every real $e$, for all sufficiently large $n$, any two vertices $v, w$ of $P_n$ whose objective gap $|x_n(v) - x_n(w)| / (\max x_n - \min x_n)$ is at least $n^{-\alpha}$ are at $s(n)$-move distance at least $n^{e}$.
--
--   *Formalization note.* The minimum in the paper's display is written as a lower bound over all such pairs of vertices, with the threshold in $n$ chosen after $\alpha$ and $e$; the minimum is not formed as a number, and no separate clause says that some pair meets the gap condition. The diameter is Mathlib's `SimpleGraph.diam` of the move graph, which is $0$ for a disconnected graph; distances between vertices that no walk joins are $0$ by the same convention; the statement asserts that the edge graph of $P_n$ is connected. The entries of the sequence at small $n$ carry no condition beyond being rational polytopes with an objective.
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean (result family 380), Apache License 2.0

import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes

open Set Filter Module

namespace OAI.Geometry.Hirsch

theorem theorem_1_1 (moves : ℕ → ℕ) (positive : ∀ n, 0 < moves n) (sub : Subpolynomial moves) :
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        Simple poly.body ∧ (graph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (graph (family n).poly.body (moves n)).diam) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ)^(-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ)^exponent ≤ (family n).poly.dist (moves n) first last := by
  sorry

end OAI.Geometry.Hirsch
