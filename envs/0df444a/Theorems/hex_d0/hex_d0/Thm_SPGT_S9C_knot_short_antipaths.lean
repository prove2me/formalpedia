-- Prove2me | Theorems.hex_d0.hex_d0.Thm_SPGT_S9C_knot_short_antipaths
-- name    : SPGT.S9C.knot_short_antipaths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:24:55.419611+00:00
-- url     : https://prove2.me/theorems/d0d0bf08-0626-543c-9d89-a0ace49d9479
-- title:
--   CRST 9.3, case $|Q_1|=|Q_2|=1$ (knot as a degenerate $K_4$ appearance)
-- statement:
--   Let $G$ be a Berge graph, and let $(P_1,P_2,Q_1,Q_2)$ be a knot in $G$ (CRST p. 108): $P_1,P_2$ are induced paths and $Q_1,Q_2$ induced antipaths, with ends $a_i,b_i$ of $P_i$ and $x_j,y_j$ of $Q_j$ given by the list orientation. Let $K$ be the subgraph induced on $V(P_1)\cup V(P_2)\cup V(Q_1)\cup V(Q_2)$. Assume that no $K_4$-enlargement appears in $G$ or in $\overline G$, and that there is no overshadowed appearance of $K_4$ in $G$ or in $\overline G$. Let $F\subseteq V(G)\setminus V(K)$ be connected, such that its set of attachments in $K$ is not local with respect to the knot. Assume moreover that $Q_1$ and $Q_2$ both have length one.
--
--   Then one of the four outcomes of CRST 9.3 holds:
--
--   1. some $f\in F$ has a neighbour set in $K$ that resolves the knot; or
--   2. (up to symmetry) there is a path $R$ in $F$ with ends $r_1,r_2$ such that $r_1,a_1$ have the same neighbours in $W=V(P_2)\cup V(Q_1)\cup V(Q_2)$, there are no edges between $R\setminus r_1$ and $W$, $r_2$ has a neighbour in $P_1\setminus a_1$, and there are no edges between $R\setminus r_2$ and $P_1\setminus a_1$; or
--   3. (up to symmetry) there is an odd path $R$ in $F$ with ends $r_1,r_2$ such that $r_1,a_1$ and $r_2,b_1$ have the same neighbours in $W$, the interior of $R$ has no neighbours in $W$, and the only possible edges between $R$ and $P_1$ are $r_1a_1$ and $r_2b_1$; or
--   4. there is $f\in F$ such that (up to symmetry) $f,x_1$ have the same neighbours in $V(P_1)\cup V(P_2)\cup V(Q_2)$ and $f$ is not adjacent to $y_1$.
--
--   This is claim (1) in the proof of CRST 9.3. In this case $K$ is a degenerate appearance of $K_4$ in $G$. The claim follows from CRST 5.8 applied to that appearance, together with an odd-hole argument for vertices whose neighbourhood saturates it.
--
--   **Formalization Note** Lengths are counted in edges, so "length one" is a list of two vertices. The "up to symmetry" relabellings are those of the platform definition `UpToKnotSymmetry`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, pp. 109-110, Theorem 9.3, proof, claim (1); uses 5.8 (p. 81).

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes

namespace SPGT.S9C

open StrongPerfectGraph.DoubleSplit

theorem knot_short_antipaths {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F))
    (hQ : Q₁.length = 2 ∧ Q₂.length = 2) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂ := by sorry

end SPGT.S9C
