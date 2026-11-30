-- Prove2me | Theorems.hex_58.hex_e0.Thm_SPGT_S61_claim6
-- name    : SPGT.S61.claim6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:11:58.556527+00:00
-- url     : https://prove2.me/theorems/58e04f22-bdc9-4f9d-aaf1-3e490ced8c3a
-- title:
--   CRST 6.1, claim (6): $B_1$ or $B_2$ long
-- statement:
--   Throughout, $L(H)$ is an appearance in the Berge graph $G$ of a 3-connected graph $J$ ($H$ a bipartite subdivision of $J$; the vertices of $L(H)$ are the edges of $H$, and two of them *meet* iff they are adjacent in $G$), $Y=V(Q)$ is the vertex set of an antipath $Q$ with ends $y_1,y_2$ and $|Y|\ge 2$, every vertex of $Y$ is major, the set $X$ of $Y$-complete vertices does not saturate $L(H)$, and for $i=1,2$ the set $X\cup X_i$ of $(Y\setminus\{y_i\})$-complete vertices does saturate $L(H)$ ($X_i$ disjoint from $X$). This is the situation of the proof of CRST 6.1 after $Y$ is chosen minimal (definition `SPGT_S61`, predicate `Setting`). Suppose $Q$ is odd, let $b,b_1,b_2,b_3,e_1,e_2$ be as in claim (4), and suppose one of the branches $B_1,B_2$ (between $b$ and $b_1,b_2$) has length greater than one. Then the theorem holds: either the hypothesis of claim (1) holds, or $J=K_4$ and $|E(H)|=8$, or the $K_{3,3}$ configuration of claim (7) holds.
--
--   **Formalization Note.** Edges of $H$ are vertices of $L(H)$ (`appVerts`); an edge is incident with branch-vertex $u$ iff it lies in `appN J R u`; branches are the rungs `R u v` (length = number of edges of the branch).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 88-89, proof of 6.1, claim (6)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

open StrongPerfectGraph.Main SPGT SPGT.S61

namespace SPGT.S61

theorem claim6 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) (hS : Setting G J R Q)
    (hodd : Odd (Q.length - 1)) (b v₁ v₂ v₃ : W) (hst : Start G J R Q b v₁ v₂ v₃)
    (hlen : 2 ≤ (R b v₁).length ∨ 2 ≤ (R b v₂).length) : Holds G J R Q := by sorry

end SPGT.S61
