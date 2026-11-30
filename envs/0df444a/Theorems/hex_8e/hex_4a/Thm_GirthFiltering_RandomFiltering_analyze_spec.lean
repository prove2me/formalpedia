-- Prove2me | Theorems.hex_8e.hex_4a.Thm_GirthFiltering_RandomFiltering_analyze_spec
-- name    : GirthFiltering.RandomFiltering.analyze_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:54.497644+00:00
-- url     : https://prove2.me/theorems/8e4a3277-8ba3-50cb-877a-55b32f5aea12
-- title:
--   Component analysis detects cycles in linear time
-- statement:
--   For every list multigraph $L$ with $m$ records, the charged component-analysis routine `analyze` (adjacency lists, iterative depth-first flooding from every endpoint, and the cycle test $\#V-\#\text{components}<m$) satisfies:
--
--   1. its cyclic flag is set if and only if $L$ contains a cycle;
--   2. its vertex count equals the number of distinct vertex IDs incident to $L$;
--   3. its mark of $x$ is nonzero exactly when $x$ is incident to $L$;
--   4. the induced representative map $\rho$ (the root of the mark, or $x$ itself when unmarked) satisfies
--   $$\rho(x)=\rho(y)\iff x\text{ and }y\text{ are joined by a path in }L,$$
--   maps incident vertices to incident vertices, and is idempotent;
--   5. its charged cost is at most $C(m+1)$ for one absolute constant $C>0$, and it is cost-additive.
--
--   This is the linear-time forest test and component contraction map used by the preprocessing step and by every round of Algorithm 2.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 2, Algorithm 2 lines 14-18 (p. 5) and the linear-time discussion on p. 4

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem analyze_spec :
    ∃ C : ℝ, 0 < C ∧ ∀ L : List ActiveEdge,
      CostAdditive (analyze L) ∧
      ((runCharged (analyze L)).2 : ℝ) ≤ C * (L.length + 1 : ℕ) ∧
      ((runCharged (analyze L)).1.cyclic = true ↔ ListCyclic L) ∧
      (runCharged (analyze L)).1.vertices = (listVertices L).card ∧
      (∀ x, (runCharged (analyze L)).1.mark x ≠ 0 ↔ x ∈ listVertices L) ∧
      (∀ x y, representative (runCharged (analyze L)).1.mark x =
          representative (runCharged (analyze L)).1.mark y ↔
        Relation.ReflTransGen (listAdj L) x y) ∧
      (∀ x ∈ listVertices L, representative (runCharged (analyze L)).1.mark x ∈ listVertices L) ∧
      (∀ x, representative (runCharged (analyze L)).1.mark
          (representative (runCharged (analyze L)).1.mark x) =
        representative (runCharged (analyze L)).1.mark x) := by sorry

end GirthFiltering.RandomFiltering
