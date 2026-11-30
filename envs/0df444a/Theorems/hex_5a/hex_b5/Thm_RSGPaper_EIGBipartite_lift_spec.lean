-- Prove2me | Theorems.hex_5a.hex_b5.Thm_RSGPaper_EIGBipartite_lift_spec
-- name    : RSGPaper.EIGBipartite.lift_spec
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T22:30:33.099588+00:00
-- url     : https://prove2.me/theorems/5ab5dcc9-0330-4689-85a0-8aa5ca534499
-- title:
--   The bipartite lift preserves EIG and the graph promise
-- statement:
--   Let G be a finite connected graph with at least two vertices. Replace each vertex by a complete bipartite fiber of side size one more than the order of G, and lift edges by joining opposite sides at matching labels. The result is connected and bipartite and has no nontrivial module. It is edge involutive exactly when G is, and the lift preserves vertex transitivity and the existence of an exchange of order dividing four at every edge.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Appendix A, Bipartite instances and completion of the reduction, https://hexagonmath.org/2611.01261v2

import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift

set_option autoImplicit false

open RSGRecognition RSGPaper RSGPaper.EIGBipartite

theorem RSGPaper.EIGBipartite.lift_spec {V : Type} [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    let H := graph G (Nat.card V + 1)
    H.Connected ∧ H.IsBipartite ∧ NoNontrivialModule H ∧
      (IsVertexTransitive G → IsVertexTransitive H) ∧ (IsEIG H ↔ IsEIG G) ∧
      ((∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) →
       (∀ u v, H.Adj u v → ∃ f : GraphAut H, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1)) := by sorry
