-- Prove2me | Theorems.hex_88.hex_4f.Thm_SPGT_S61_claim2
-- name    : SPGT.S61.claim2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:12:14.150644+00:00
-- url     : https://prove2.me/theorems/884fdf21-0e92-5e85-b859-44bbbe9f72b5
-- title:
--   CRST 6.1, claim (2): no 4-cycle with edges in $X_1,X_2,X,X$
-- statement:
--   Throughout, $L(H)$ is an appearance in the Berge graph $G$ of a 3-connected graph $J$ ($H$ a bipartite subdivision of $J$; the vertices of $L(H)$ are the edges of $H$, and two of them *meet* iff they are adjacent in $G$), $Y=V(Q)$ is the vertex set of an antipath $Q$ with ends $y_1,y_2$ and $|Y|\ge 2$, every vertex of $Y$ is major, the set $X$ of $Y$-complete vertices does not saturate $L(H)$, and for $i=1,2$ the set $X\cup X_i$ of $(Y\setminus\{y_i\})$-complete vertices does saturate $L(H)$ ($X_i$ disjoint from $X$). This is the situation of the proof of CRST 6.1 after $Y$ is chosen minimal (definition `SPGT_S61`, predicate `Setting`). Suppose $Q$ is odd. Then there is no cycle of $H$ with edge set $\{h_1,h_2,h_3,h_4\}$ in order such that the common end of $h_1,h_2$ is a branch-vertex,
--   $$h_1\in X_1,\quad h_2\in X_2,\quad h_3,h_4\in X.$$
--
--   In $L(H)$ the four edges induce a 4-cycle $h_1$-$h_2$-$h_3$-$h_4$ (consecutive ones meet, opposite ones do not).
--
--   **Formalization Note.** Edges of $H$ are vertices of $L(H)$ (`appVerts`); an edge is incident with branch-vertex $u$ iff it lies in `appN J R u`; branches are the rungs `R u v` (length = number of edges of the branch).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 87, proof of 6.1, claim (2)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

open StrongPerfectGraph.Main SPGT SPGT.S61

namespace SPGT.S61

theorem claim2 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (u : W) (h₁ h₂ h₃ h₄ : V) (h1u : h₁ ∈ appN J R u) (h2u : h₂ ∈ appN J R u)
    (h1X : h₁ ∈ Xone G Q) (h2X : h₂ ∈ Xtwo G Q) (h3 : h₃ ∈ appVerts J R) (h4 : h₄ ∈ appVerts J R)
    (h3X : h₃ ∈ Ycomp G Q) (h4X : h₄ ∈ Ycomp G Q) (a23 : G.Adj h₂ h₃) (a34 : G.Adj h₃ h₄)
    (a41 : G.Adj h₄ h₁) (n13 : ¬ G.Adj h₁ h₃) (n24 : ¬ G.Adj h₂ h₄) : False := by sorry

end SPGT.S61
