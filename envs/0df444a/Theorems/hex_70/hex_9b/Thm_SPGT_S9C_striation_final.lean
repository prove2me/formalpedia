-- Prove2me | Theorems.hex_70.hex_9b.Thm_SPGT_S9C_striation_final
-- name    : SPGT.S9C.striation_final
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:31:22.796162+00:00
-- url     : https://prove2.me/theorems/709bb1e1-9b1f-5345-b438-a3a6a4cdde89
-- title:
--   CRST 9.5, final step: a minimal counterexample cannot exist
-- statement:
--   Let $G$ be a Berge graph such that no $K_4$-enlargement appears in $G$ or in $\overline G$, and no appearance of $K_4$ in $G$ or in $\overline G$ is overshadowed. Let $L$ be a maximal striation in $G$, with strips $S_i=(A_i,C_i,B_i)$ $(1\le i\le m)$ and antistrips $T_j=(X_j,Z_j,Y_j)$ $(1\le j\le n)$. Let $F\subseteq V(G)\setminus V(L)$ be connected, such that for each $f\in F$ the set of neighbours of $f$ in $V(L)$ is local with respect to $L$. Let $X$ be the set of attachments of $F$ in $V(L)$.
--
--   Assume that $F$ is a **minimal counterexample** to CRST 9.5:
--
--   1. $X$ is not local with respect to $L$; and
--   2. for every connected proper subset $F'\subsetneq F$, the set of attachments of $F'$ in $V(L)$ is local with respect to $L$.
--
--   Assume moreover the conclusions of claims (1)–(3): $X$ meets exactly one strip, and no antirung is contained in $X$. Then we have a contradiction.
--
--   This is the final paragraph of the proof of CRST 9.5. Since $X$ is not local, a vertex of $X\cap V(S_1)$ and a vertex of $X\cap V(T_1)$ are nonadjacent. Applying 9.3 to suitable knots shows that $F$ is a path $f_1\text{-}\cdots\text{-}f_k$ which can be added to $S_1$, contradicting the maximality of $L$.
--
--   **Formalization Note** `L.allStripVerts` is $V(S_1)\cup\dots\cup V(S_m)$. A $T_j$-antirung is a rung of $(X_j,Z_j,Y_j)$ in $\overline G$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 116, Theorem 9.5, proof, last paragraph; uses 9.1, 9.3.

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

namespace SPGT.S9C

open StrongPerfectGraph.DoubleSplit Striation

theorem striation_final {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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
      IsLocalForStriation G L (attachments G L.verts F'))
    (h1 : (∃ v ∈ attachments G L.verts F, v ∈ L.allStripVerts))
    (h2 : (∀ i i' : Fin L.m, (attachments G L.verts F ∩ L.stripVerts i).Nonempty →
      (attachments G L.verts F ∩ L.stripVerts i').Nonempty → i = i'))
    (h3 : (∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → ∃ v ∈ q, v ∉ attachments G L.verts F)) :
    False := by sorry

end SPGT.S9C
