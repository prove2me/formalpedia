-- Prove2me | Theorems.hex_a6.hex_f1.Thm_DetStreamClique_MaxClique_Counting_exists_ramsey_graph
-- name    : DetStreamClique.MaxClique.Counting.exists_ramsey_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:05:09.006397+00:00
-- url     : https://prove2.me/theorems/a6f16791-d95c-42d1-bc37-d119ea06018b
-- title:
--   A graph with $\omega(G),\omega(\overline G)\le 3\log_2 n$
-- statement:
--   For every integer $n\ge2$ there is a simple graph $G$ on the vertex set $\{0,\dots,n-1\}$ such that every clique of $G$ and every clique of its complement $\overline G$ (equivalently, every independent set of $G$) has at most $3\log_2 n$ vertices:
--   $$\omega(G)\le 3\log_2 n\qquad\text{and}\qquad \omega(\overline G)\le 3\log_2 n .$$
--
--   This is the existence statement behind Claim 5 of the source: by Proposition 2.1 both $G\sim G_{n,1/2}$ and its complement have clique number at most $3\log_2 n$ with probability at least $1-1/n$ each, so for $n\ge3$ a graph with both properties exists; for small $n$ the bound is trivial. In the lower-bound argument this graph serves as the fixed base graph $G_{\mathrm{Base}}$.
-- source:
--   Adithya Diddapur, Deterministic Streaming Lower Bounds for Approximate Maximum Clique and Maximum Independent Set, STOC 2027 submission #248, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/248.pdf, Proposition 2.1 (p. 6) combined with the union bound of Claim 5 (p. 14); here in its deterministic existence form (Erdős 1947 counting).

import Mathlib
import Definitions.hex_05.hex_0b.Def_DetStreamClique_MaxClique_Graphs

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Counting

/-- Deterministic consequence of Proposition 2.1 (p. 6), applied to a graph and its
complement as in Claim 5 (p. 14): some graph on Fin n has neither a clique nor an
independent set with more than 3 log₂ n vertices. -/
theorem exists_ramsey_graph (n : ℕ) (hn : 2 ≤ n) :
    ∃ G : Graph n,
      (∀ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) →
        (U.card : ℝ) ≤ 3 * Real.logb 2 (n : ℝ)) ∧
      (∀ U : Finset (Fin n), Gᶜ.IsClique (U : Set (Fin n)) →
        (U.card : ℝ) ≤ 3 * Real.logb 2 (n : ℝ)) := by sorry

end DetStreamClique.MaxClique.Counting
