-- Prove2me | Theorems.hex_77.hex_c6.Thm_OAI_Geometry_Hirsch_theorem_1_2
-- name    : OAI.Geometry.Hirsch.theorem_1_2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T19:49:12.032368+00:00
-- url     : https://prove2.me/theorems/77c6d3d6-0ff7-5183-aec3-18db6fee856e
-- title:
--   Theorem 1.2 — prescribed dimension and facet excess, distance at least cE·min{E^a, d^b}
-- statement:
--   OpenAI, p. 2: “**Theorem 1.2** (Prescribed dimension and facet excess). For any $a, b > 0$ there exist $c, \delta > 0$ such that, for all integers $d, E$ with $m = \min\{d, E\}$ sufficiently large, some rational simple $d$-polytope with exactly $d + E$ facets has two vertices requiring at least $$cE \min\{E^a, d^b\}$$ moves across faces of dimension at most $\lfloor m^{\delta} \rfloor$.”
--
--   The statement: for all real $a, b > 0$ there are real $c, \delta > 0$ and a natural number $m_0$ such that for all natural numbers $d, E$ with $\min\{d, E\} \ge m_0$ there is a rational polytope $P$ that is simple, has a connected edge graph, has dimension $d$ and exactly $d + E$ facets, and has vertices $v, w$ with
--   $$cE \min\{E^{a}, d^{b}\} \le \mathrm{dist}_{\lfloor \min\{d,E\}^{\delta} \rfloor}(v, w).$$
--
--   *Formalization note.* The distance is Mathlib's graph distance in the move graph, which is $0$ between vertices that no walk joins; the statement asserts that the edge graph is connected. The dimension $d$ is that of the polytope's body, which may lie in a larger ambient space.
-- source:
--   OpenAI, Superpolynomial graph diameter of simple polytopes, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf, p. 2, Theorem 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean (result family 380), Apache License 2.0

import Definitions.hex_75.hex_ed.Def_OAIHirschPolytopes

open Set Filter Module

namespace OAI.Geometry.Hirsch

theorem theorem_1_2 :
  ∀ a b : ℝ, 0 < a → 0 < b → ∃ c delta : ℝ, 0 < c ∧ 0 < delta ∧
    ∃ threshold : ℕ, ∀ d excess : ℕ, threshold ≤ min d excess →
      ∃ poly : Polytope, Simple poly.body ∧ (graph poly.body 1).Connected ∧
        poly.dimension = d ∧ poly.facetCount = d + excess ∧
        ∃ first last : poly.V,
          c * excess * min ((excess : ℝ) ^ a) ((d : ℝ) ^ b) ≤
            poly.dist ⌊((min d excess : ℕ) : ℝ) ^ delta⌋₊ first last := by
  sorry

end OAI.Geometry.Hirsch
