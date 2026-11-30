-- Prove2me | Theorems.hex_8c.hex_82.Thm_SPGT_S9C_striation_claim2
-- name    : SPGT.S9C.striation_claim2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:31:38.405244+00:00
-- url     : https://prove2.me/theorems/8c82ef71-05e6-42ee-8f50-50d65dc0860f
-- title:
--   CRST 9.5, claim (2): the attachments of a minimal counterexample meet at most one strip
-- statement:
--   Let $G$ be a Berge graph such that no $K_4$-enlargement appears in $G$ or in $\overline G$, and no appearance of $K_4$ in $G$ or in $\overline G$ is overshadowed. Let $L$ be a maximal striation in $G$, with strips $S_i=(A_i,C_i,B_i)$ $(1\le i\le m)$ and antistrips $T_j=(X_j,Z_j,Y_j)$ $(1\le j\le n)$. Let $F\subseteq V(G)\setminus V(L)$ be connected, such that for each $f\in F$ the set of neighbours of $f$ in $V(L)$ is local with respect to $L$. Let $X$ be the set of attachments of $F$ in $V(L)$.
--
--   Assume that $F$ is a **minimal counterexample** to CRST 9.5:
--
--   1. $X$ is not local with respect to $L$; and
--   2. for every connected proper subset $F'\subsetneq F$, the set of attachments of $F'$ in $V(L)$ is local with respect to $L$.
--
--   Then $X$ meets at most one of $V(S_1),\dots,V(S_m)$: if $X\cap V(S_i)\ne\emptyset$ and $X\cap V(S_{i'})\ne\emptyset$, then $i=i'$.
--
--   This is claim (2) in the proof of CRST 9.5 (the at-most-one half; the at-least-one half is claim (1)). It applies CRST 9.3 to a knot made from rungs of a twist.
--
--   **Formalization Note** `L.allStripVerts` is $V(S_1)\cup\dots\cup V(S_m)$. A $T_j$-antirung is a rung of $(X_j,Z_j,Y_j)$ in $\overline G$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 115, Theorem 9.5, proof, claim (2); uses 9.3.

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

namespace SPGT.S9C

open StrongPerfectGraph.DoubleSplit Striation

theorem striation_claim2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (F : Set V) (hFdisj : Disjoint F L.verts) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFloc : ∀ f ∈ F, IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v})
    (hnl : ¬ IsLocalForStriation G L (attachments G L.verts F))
    (hmin : ∀ F' : Set V, F' ⊂ F → StrongPerfectGraph.Main.IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F')) :
    (∀ i i' : Fin L.m, (attachments G L.verts F ∩ L.stripVerts i).Nonempty →
      (attachments G L.verts F ∩ L.stripVerts i').Nonempty → i = i') := by sorry

end SPGT.S9C
