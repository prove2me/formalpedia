-- Prove2me | Theorems.hex_6c.hex_7c.Thm_RSGPaper_prop_2_12_rsg_regular_even
-- name    : RSGPaper.prop_2_12_rsg_regular_even
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T22:36:22.58475+00:00
-- url     : https://prove2.me/theorems/6c7c46c3-04e8-5699-98e2-869426cdde85
-- title:
--   Connected RSGs are regular of positive even degree
-- statement:
--   Let $G$ be a connected finite Riemannian symmetric graph with at least two vertices. Then there is an integer $k>0$, $k$ even, such that every vertex of $G$ has degree exactly $k$.
--
--   **Formalization Note** "Except the singleton" is expressed by requiring at least two vertices.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 2.12 (p. 6)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure

open RSGRecognition

namespace RSGPaper

theorem prop_2_12_rsg_regular_even {V : Type} [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (hconn : G.Connected) (hG : IsRSG G) :
    ∃ k : ℕ, 0 < k ∧ Even k ∧ ∀ v : V, (G.neighborSet v).ncard = k := by sorry

end RSGPaper
