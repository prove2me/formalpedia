-- Prove2me | Theorems.hex_97.hex_80.Thm_RSGPaper_prop_2_2_vig_even_degree
-- name    : RSGPaper.prop_2_2_vig_even_degree
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T22:18:34.626377+00:00
-- url     : https://prove2.me/theorems/978058f7-ad0f-5189-a9fc-74462503399c
-- title:
--   Vertex involutive graphs have even degrees
-- statement:
--   Let $G$ be a finite vertex involutive graph (VIG): every vertex $u$ has an automorphism $s_u$ of exact order two fixing $u$ and moving every neighbour of $u$. Then
--
--   1. every vertex has even degree;
--   2. every connected component has an Eulerian circuit: for every vertex $v$ there is a closed trail at $v$ traversing every edge of the component of $v$;
--   3. $G$ is bridgeless.
--
--   This is the first structural consequence of the vertex condition and is used for the regularity of Riemannian symmetric graphs.
--
--   **Formalization Note** The Eulerian property is stated as the existence, at every vertex, of a closed trail containing every edge of its component (for an isolated vertex the empty walk).
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 2.2 (p. 4)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Trails

open RSGRecognition

namespace RSGPaper

theorem prop_2_2_vig_even_degree {V : Type} [Finite V] (G : SimpleGraph V) (hG : IsVIG G) :
    (∀ u : V, Even (G.neighborSet u).ncard) ∧
    (∀ v : V, ∃ p : G.Walk v v, p.IsTrail ∧
      ∀ x y : V, G.Adj x y → G.Reachable v x → s(x, y) ∈ p.edges) ∧
    (∀ x y : V, G.Adj x y → ¬ G.IsBridge s(x, y)) := by sorry

end RSGPaper
