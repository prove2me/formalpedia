-- Prove2me | Theorems.hex_ce.hex_f4.Thm_SPGT_S58q_nondeg_enlargement_bridge
-- name    : SPGT.S58q.nondeg_enlargement_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:58.018335+00:00
-- url     : https://prove2.me/theorems/cef49546-69bc-5608-a6e9-fdb4b5ca8c80
-- title:
--   Nondegenerate enlargement appearances: rung form implies subdivision form
-- statement:
--   This lemma translates the existence of a nondegenerate appearance of a $J$-enlargement from the rung encoding to the subdivision encoding (CRST, p. 75).
--
--   Let $J$ be a graph and $G$ a finite graph. Suppose there are a graph $J'$ and a family of rungs $R'$ such that
--
--   1. $J'$ is a $J$-enlargement: $J'$ is 3-connected and contains a proper subgraph which is a subdivision of $J$ (given by an injection of $V(J)$ and internally disjoint tracks, with some edge of $J'$ on no track);
--   2. $R'$ is an appearance of $J'$ in $G$ in the rung encoding (induced paths of $G$ standing for the line graphs of the branches of a bipartite subdivision of $J'$);
--   3. this appearance is nondegenerate.
--
--   Then some $J$-enlargement $J''$ has a nondegenerate appearance in $G$ in the subdivision sense: there are a bipartite subdivision $H$ of $J''$ such that $L(H)$ is not degenerate and $L(H)$ is isomorphic to an induced subgraph of $G$.
--
--   It is used to transfer the conclusion of the rung-form version of CRST 7.5 to the subdivision-form statement.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), pp. 72, 74-75 (subdivisions, appearances, degenerate appearances, J-enlargements), statement 7.5

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears

namespace SPGT.S58q

theorem nondeg_enlargement_bridge {W V : Type*} [Fintype V] (J : SimpleGraph W) (G : SimpleGraph V)
    (h : SPGT.EnlargementAppearsNondeg J G) :
    StrongPerfectGraph.LineGraph.HasNondegenerateEnlargementAppearance J G := by sorry

end SPGT.S58q
