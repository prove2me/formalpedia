-- Prove2me | Theorems.hex_d3.hex_71.Thm_VHC_YoungControl_vertex_rankings_encoding_polytime
-- name    : VHC.YoungControl.vertex_rankings_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T01:03:50.374363+00:00
-- url     : https://prove2.me/theorems/d371200b-d33e-5568-aed4-7c2cd27acb28
-- title:
--   Polynomial-time construction of the graph vertex rankings
-- statement:
--   A deterministic polynomial-time Cook machine maps a distinguished vertex, edge list, ordered candidate tests, and selected vertices to their ordered logical rankings. For each vertex the ranking uses undirected adjacency to the distinguished vertex and the tests containing that vertex. Malformed input is rejected with the empty word.
-- source:
--   VHC.YoungControl.graphElection in the Young voter-control construction for Very Hard Electoral Control Problems, Theorems 9–10, https://arxiv.org/abs/1811.05438.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

namespace VHC.YoungControl
theorem vertex_rankings_encoding_polytime : ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
    (∀ x : ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ, f (Code.code x) =
      Code.code (x.2.2.2.map (fun u => vertexBallot x.2.2.1 (adjacentTo x.2.1 x.1 u) u))) ∧
    ∀ w, (¬ ∃ x : ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ, w = Code.code x) → f w = [] := by sorry
end VHC.YoungControl
