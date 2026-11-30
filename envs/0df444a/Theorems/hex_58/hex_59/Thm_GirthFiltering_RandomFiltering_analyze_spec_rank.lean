-- Prove2me | Theorems.hex_58.hex_59.Thm_GirthFiltering_RandomFiltering_analyze_spec_rank
-- name    : GirthFiltering.RandomFiltering.analyze_spec_rank
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:15:57.857308+00:00
-- url     : https://prove2.me/theorems/58594fd3-d468-522f-83d8-b99ff545c34b
-- title:
--   Rank criterion: a multigraph is a forest iff $m=|V|-c$
-- statement:
--   Let $L$ be a finite list multigraph of edge records on natural-number vertex IDs (loops and parallel records allowed), with $m=|L|$ records, vertex set $V$ (the IDs incident to some record) and connectivity relation $x\sim y$ ("$x$ and $y$ are joined by a path in $L$"). Let $\varphi:\mathbb N\to\mathbb N$ separate exactly the connected components on $V$:
--   $$\varphi(x)=\varphi(y)\iff x\sim y\qquad(x,y\in V).$$
--   Then $|\varphi(V)|=c$ is the number of connected components, and
--   $$L\text{ contains a cycle}\iff |V|-c<m .$$
--
--   This is the classical rank criterion for multigraphs: every multigraph satisfies $m\ge |V|-c$, with equality exactly for forests. It is the cycle test used by the component-analysis routine of Algorithm 2.
--
--   **Formalization Note** The subtraction is truncated natural-number subtraction; since $c\le|V|$ this is the usual difference.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 2, Algorithm 2 lines 15-18 (p. 5): cycle test for $H^+$; standard forest rank criterion

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem analyze_spec_rank (L : List ActiveEdge) (φ : ℕ → ℕ)
    (hφ : ∀ x ∈ listVertices L, ∀ y ∈ listVertices L,
      φ x = φ y ↔ Relation.ReflTransGen (listAdj L) x y) :
    ListCyclic L ↔ (listVertices L).card - ((listVertices L).image φ).card < L.length := by sorry

end GirthFiltering.RandomFiltering
