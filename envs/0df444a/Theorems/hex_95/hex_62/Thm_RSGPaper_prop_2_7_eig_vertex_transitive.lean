-- Prove2me | Theorems.hex_95.hex_62.Thm_RSGPaper_prop_2_7_eig_vertex_transitive
-- name    : RSGPaper.prop_2_7_eig_vertex_transitive
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T22:30:23.387274+00:00
-- url     : https://prove2.me/theorems/95628e4a-05ad-585a-af2f-e6eaa42706d3
-- title:
--   Connected edge involutive graphs are vertex-transitive
-- statement:
--   Let $G$ be a connected edge involutive graph (EIG): every edge $\{u,v\}$ has an automorphism of exact order two exchanging $u$ and $v$. Then $\operatorname{Aut}(G)$ acts transitively on the vertices of $G$.
--
--   Combined with Proposition 2.2 this gives the regularity of connected Riemannian symmetric graphs.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 2.7 (p. 5)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure

open RSGRecognition

namespace RSGPaper

theorem prop_2_7_eig_vertex_transitive {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hG : IsEIG G) : IsVertexTransitive G := by sorry

end RSGPaper
