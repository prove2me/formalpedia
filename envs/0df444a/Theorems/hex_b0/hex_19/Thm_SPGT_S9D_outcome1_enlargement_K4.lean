-- Prove2me | Theorems.hex_b0.hex_19.Thm_SPGT_S9D_outcome1_enlargement_K4
-- name    : SPGT.S9D.outcome1_enlargement_K4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:53.482875+00:00
-- url     : https://prove2.me/theorems/b019651a-9896-55bf-8806-7a9169e87b98
-- title:
--   Outcome 5.8.1 for $K_4$ gives an appearance of a $K_4$-enlargement
-- statement:
--   Let $G$ be a Berge graph and $L(H)$ an appearance of $K_4$ in $G$ (degenerate or not). Write $\delta_H(c)$ for the set of edges of $H$ at a vertex $c$ of $H$, viewed as vertices of $L(H)$. Let $P$ be an induced path of $G$, disjoint from $V(L(H))$, with ends $p_1,p_2$. Suppose there are vertices $c_1,c_2$ of $H$ (branch vertices or internal vertices of branches) that do not lie on a common branch of $H$, such that
--
--   1. $p_1$ is complete to $\delta_H(c_1)$ and $p_2$ is complete to $\delta_H(c_2)$, and
--   2. there are no other edges between $V(P)$ and $V(L(H))$.
--
--   Then some $K_4$-enlargement appears in $G$.
--
--   This is the observation used throughout CRST after 5.8 ("if 5.8.1 holds then there is an appearance of a $J$-enlargement"): $H$ together with a new path from $c_1$ to $c_2$ is a bipartite subdivision of a 3-connected graph that properly contains a subdivision of $K_4$, and $L$ of it is induced in $G$. In 9.3 (p. 110) it is applied to a degenerate appearance coming from a knot, so no nondegeneracy assumption is made here.
--
--   **Formalization Note** The appearance is given by rung lists (definition `SPGT_LineGraph`). Vertices of $H$ are encoded as `inl v` (branch vertex $v$) or `inr (u, v, k)` (the $(k+1)$-th internal vertex of the branch $B_{uv}$), and `HDelta` is $\delta_H$. The conclusion is the mission's `EnlargementAppears` (subdivision-and-embedding form).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, 5.8 outcome 1 (p. 81) as used in the proof of 9.3, p. 110

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears

namespace SPGT.S9D

theorem outcome1_enlargement_K4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (R : Fin 4 → Fin 4 → List V)
    (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R)
    (P : List V) (hP : StrongPerfectGraph.Main.IsInducedPath G P)
    (hPd : ∀ z ∈ P, z ∉ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : Fin 4 ⊕ (Fin 4 × Fin 4 × ℕ)) (hc₁ : SPGT.IsHVertex (⊤ : SimpleGraph (Fin 4)) R c₁)
    (hc₂ : SPGT.IsHVertex (⊤ : SimpleGraph (Fin 4)) R c₂)
    (hnb : ¬ (∃ a b, (⊤ : SimpleGraph (Fin 4)).Adj a b ∧ SPGT.HOnBranch c₁ a b ∧ SPGT.HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ SPGT.HDelta (⊤ : SimpleGraph (Fin 4)) R c₁, G.Adj p₁ x)
    (hd₂ : ∀ x ∈ SPGT.HDelta (⊤ : SimpleGraph (Fin 4)) R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) R, G.Adj z x →
      (z = p₁ ∧ x ∈ SPGT.HDelta (⊤ : SimpleGraph (Fin 4)) R c₁) ∨
      (z = p₂ ∧ x ∈ SPGT.HDelta (⊤ : SimpleGraph (Fin 4)) R c₂)) :
    StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G := by sorry

end SPGT.S9D
