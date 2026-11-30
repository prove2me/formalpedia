-- Prove2me | Theorems.hex_a5.hex_2d.Thm_SPGT_S9D_knot_appearance
-- name    : SPGT.S9D.knot_appearance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:43:46.838587+00:00
-- url     : https://prove2.me/theorems/a52d4a4f-bb2f-58c6-995f-fb92e38be066
-- title:
--   A knot with one-edge antipaths is a degenerate appearance of $K_4$
-- statement:
--   Let $G$ be a graph and $(P_1,P_2,Q_1,Q_2)$ a knot in $G$ whose antipaths have one edge, $Q_1=x_1\text{-}y_1$ and $Q_2=x_2\text{-}y_2$; let $a_i,b_i$ be the first and last vertex of $P_i$, and suppose $P_1$ and $P_2$ have an even number of vertices (odd length; by 9.1 this holds automatically in a Berge graph). Then the rungs
--
--   $$
--   R_{01}=P_1,\quad R_{23}=P_2,\quad R_{02}=x_1,\quad R_{13}=y_1,\quad R_{03}=x_2,\quad R_{12}=y_2
--   $$
--
--   (definition `SPGT_S9D`) form an appearance $L(H)$ of $K_4$ in $G$ which is degenerate (the branch vertices $0,2,1,3$ lie on a $4$-cycle of $H$ formed by branches of length one). Its vertex set is the vertex set of the knot, and
--
--   $$
--   \delta_H(0)=\{a_1,x_1,x_2\},\quad \delta_H(1)=\{b_1,y_1,y_2\},\quad \delta_H(2)=\{x_1,y_2,a_2\},\quad \delta_H(3)=\{x_2,y_1,b_2\}.
--   $$
--
--   This is the observation of CRST p. 108 that a degenerate appearance of $K_4$ is the same thing as a knot whose antipaths have length one; it is used to apply 5.8 and 6.1 to knots in the proof of 9.3.
--
--   **Formalization Note** Appearances are encoded by rung lists (definition `SPGT_LineGraph`, `IsAppearance`); a list's length is its number of vertices, so "odd length" of $P_i$ is `Even P.length`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 108 (paragraph before 9.1) and 9.2, p. 109

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_fd.hex_d2.Def_SPGT_S9D

open StrongPerfectGraph.DoubleSplit SPGT

namespace SPGT.S9D

theorem knot_appearance {V : Type*} (G : SimpleGraph V) (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V)
    (hK : IsKnot G P₁ P₂ [x₁, y₁] [x₂, y₂]) (he₁ : Even P₁.length) (he₂ : Even P₂.length) :
    IsAppearance (⊤ : SimpleGraph (Fin 4)) G (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ∧
    IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ∧
    appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) =
      knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂] ∧
    ∀ a₁ b₁ a₂ b₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
      P₂.head? = some a₂ → P₂.getLast? = some b₂ →
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 0 = {a₁, x₁, x₂} ∧
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 1 = {b₁, y₁, y₂} ∧
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 2 = {x₁, y₂, a₂} ∧
      appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) 3 = {x₂, y₁, b₂} := by sorry

end SPGT.S9D
