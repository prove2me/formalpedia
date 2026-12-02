-- Prove2me | Theorems.hex_65.hex_90.Thm_OAI_Geometry_Hirsch_not_polynomialHirsch
-- name    : OAI.Geometry.Hirsch.not_polynomialHirsch
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T19:49:01.728081+00:00
-- url     : https://prove2.me/theorems/6590f312-ed4b-50db-a549-750acade355b
-- title:
--   Theorem 1.1, s(n) = 1 — the polynomial Hirsch conjecture is false: no polynomial in the facet count bounds all edge distances
-- statement:
--   OpenAI, p. 1: “Taking $s(n) = 1$ disproves the polynomial Hirsch conjecture.”
--
--   The statement: there do not exist natural numbers $C$ and $k$ such that for every rational polytope $P$ that is simple and has a connected edge graph, and all vertices $v, w$ of $P$, the edge distance from $v$ to $w$ is at most $C\,(n + 1)^{k}$, where $n$ is the number of facets of $P$.
--
--   *Formalization note.* The conjecture is negated in the form of a bound in the facet count $n$ alone, over bounded simple rational polytopes with connected edge graph; the dimension does not occur in the bound. Only the negation is asserted: the family by which the paper obtains it, one polytope for every large $n$ with exactly $n$ facets, dimension $n^{o(1)}$ and superpolynomial diameter, is not part of this statement and is stated in [`OAI.Geometry.Hirsch.superpolynomial_graph_diameter`](https://prove2.me/theorems/15e977df-def8-5ca8-a0d4-4689afebe770). The paper describes the question Santos's example left open as “the possibility that some polynomial in $n$ bounds all such distances” (p. 1).
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf, p. 1, the polynomial Hirsch conjecture is false; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean (result family 380), Apache License 2.0

import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes

open Set Filter Module

namespace OAI.Geometry.Hirsch

theorem not_polynomialHirsch :
  ¬ (∃ coeff power : ℕ, ∀ poly : Polytope, Simple poly.body → (graph poly.body 1).Connected →
    ∀ first last : poly.V, poly.dist 1 first last ≤ coeff * (poly.facetCount + 1) ^ power) := by
  sorry

end OAI.Geometry.Hirsch
