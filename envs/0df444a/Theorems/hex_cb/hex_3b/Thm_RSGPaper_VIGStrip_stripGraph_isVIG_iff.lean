-- Prove2me | Theorems.hex_cb.hex_3b.Thm_RSGPaper_VIGStrip_stripGraph_isVIG_iff
-- name    : RSGPaper.VIGStrip.stripGraph_isVIG_iff
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T21:09:20.19749+00:00
-- url     : https://prove2.me/theorems/cb3b8f5a-e4f3-5690-b224-8a5e59ff336e
-- title:
--   Appendix Lemma A.3 — The VIG strip construction
-- statement:
--   Let $H$ be a finite graph without isolated vertices and with maximum degree at most $d$. Let $u,v$ be distinct nonadjacent vertices. Duplicate each vertex into two independent copies and replace each edge by all four edges between the corresponding pairs. In each layer add an independent strip of $2d+2$ new vertices, each joined to the copies of $u$ and $v$ in that layer. The resulting graph is vertex-involutive if and only if $H$ has an involutive automorphism exchanging $u$ and $v$.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Appendix Lemma A.3, p. 17, https://hexagonmath.org/2611.01261v2

import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Set.Card

set_option autoImplicit false

theorem RSGPaper.VIGStrip.stripGraph_isVIG_iff {V : Type} [Finite V] {G : SimpleGraph V} {u v : V} (d : ℕ)
    (distinct : u ≠ v) (noEdge : ¬ G.Adj u v) (noIsolated : ∀ x, ∃ y, G.Adj x y)
    (bounded : ∀ y, (G.neighborSet y).ncard ≤ d) :
    RSGPaper.IsVIG (RSGPaper.VIGStrip.stripGraph G u v d) ↔
      ∃ g : RSGRecognition.GraphAut G, g * g = 1 ∧ g.val u = v := by sorry
