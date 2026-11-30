-- Prove2me | Theorems.hex_8a.hex_fc.Thm_SPGT_S58_lemma_5_5
-- name    : SPGT.S58.lemma_5_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:46:21.73213+00:00
-- url     : https://prove2.me/theorems/8afca689-c5ca-5622-9628-59aacbd84675
-- title:
--   CRST 5.5 (2-separations of cyclically 3-connected graphs)
-- statement:
--   Let $H$ be a subdivision of a 3-connected graph $J$ (a cyclically 3-connected graph), with branches $P_{uv}$ for the edges $uv$ of $J$. Let $C,D$ be subgraphs of $H$ with $C\cup D=H$ and $|V(C)\cap V(D)|\le 2$, and with $V(C)\ne V(H)$ and $V(D)\ne V(H)$. Then one of $C,D$ is contained in a branch of $H$.
--
--   This says that the only separations of order at most two in a cyclically 3-connected graph are the trivial ones cutting off part of a single branch.
--
--   **Formalization Note** Subgraphs are represented by their vertex sets $C,D$: $C\cup D=V(H)$ and every edge of $H$ has both ends in $C$ or both ends in $D$. Containment in a branch is containment of the vertex set in the vertex set of some branch $P_{uv}$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, p. 76, statement 5.5

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision

open StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem lemma_5_5 {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) (C D : Set U) (hCD : C ∪ D = Set.univ)
    (hE : ∀ a b, H.Adj a b → (a ∈ C ∧ b ∈ C) ∨ (a ∈ D ∧ b ∈ D))
    (hI : (C ∩ D).ncard ≤ 2) (hC : C ≠ Set.univ) (hD : D ≠ Set.univ) :
    ∃ u v, J.Adj u v ∧ (C ⊆ {z | z ∈ P u v} ∨ D ⊆ {z | z ∈ P u v}) := by sorry

end SPGT.S58
