-- Prove2me | Theorems.hex_7c.hex_3e.Thm_RSGPaper_eig_3sat_semantic_reduction
-- name    : RSGPaper.eig_3sat_semantic_reduction
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T00:08:35.400138+00:00
-- url     : https://prove2.me/theorems/7c3eee68-48e5-5c51-a1f2-64dd69e1a470
-- title:
--   3-SAT to edge involution on connected bipartite graphs with the structural promises
-- statement:
--   For every 3-CNF formula, there exists a finite simple graph that is connected, vertex-transitive, bipartite, and has no nontrivial modules. The graph is edge involutive exactly when the formula is satisfiable. Every edge has an exchanging automorphism whose fourth power is the identity. This is the graph-theoretic and satisfiability part of Theorem 4.2.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, version 2, Theorem 4.2 and Appendix A, https://hexagonmath.org/2611.01261v2

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
open RSGRecognition RSGPaper

namespace RSGPaper

theorem eig_3sat_semantic_reduction (F : RSGRecognition.Formula) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
      NoNontrivialModule G ∧ (IsEIG G ↔ RSGRecognition.Satisfiable F) ∧
      (∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1) := by sorry

end RSGPaper
