-- Prove2me | Theorems.hex_7c.hex_4d.Thm_SPGT_S13_no_nine_vertex_even_prism
-- name    : SPGT.S13.no_nine_vertex_even_prism
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:14.002139+00:00
-- url     : https://prove2.me/theorems/7c4dcc85-dfdb-51ac-a7a9-8b2d37cc7360
-- title:
--   A graph with a long odd prism is not the 9-vertex even prism, nor its complement
-- statement:
--   Let $G$ be a finite graph that contains a long odd prism as an induced subgraph, i.e. three induced paths of odd length, at least one of length $\ge 3$, forming a prism. Then
--
--   $$G \not\cong \Pi_9 \quad\text{and}\quad \overline{G} \not\cong \Pi_9,$$
--
--   where $\Pi_9$ denotes the even prism on nine vertices (three paths of length two joining two disjoint triangles, every vertex of the graph lying on the prism).
--
--   This is the observation in the first lines of the proof of 13.4 ("since $G$ contains a long odd prism, $G,\overline G$ are not even prisms"), which rules out the exceptional outcome of 10.6 for $G$ and for $\overline G$.
--
--   **Formalization Note.** Uses `SPGT.ContainsLongOddPrism` and `SPGT.IsNineVertexEvenPrism` from the definition `SPGT_Core`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 13, proof of 13.4, p. 152 (first paragraph)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core

namespace SPGT.S13

theorem no_nine_vertex_even_prism {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hP : SPGT.ContainsLongOddPrism G) :
    ¬ SPGT.IsNineVertexEvenPrism G ∧ ¬ SPGT.IsNineVertexEvenPrism Gᶜ := by sorry

end SPGT.S13
