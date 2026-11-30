-- Prove2me | Theorems.hex_bc.hex_ac.Thm_SPGT_S9C_knot_major_unsaturated
-- name    : SPGT.S9C.knot_major_unsaturated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:24:54.933769+00:00
-- url     : https://prove2.me/theorems/bcac7fb1-493b-55a2-acf3-f5e111757122
-- title:
--   CRST 9.3, case $|P_1|=|P_2|=1$, all of $F$ major, common non-neighbours not saturating
-- statement:
--   Let $G$ be a Berge graph, and let $(P_1,P_2,Q_1,Q_2)$ be a knot in $G$ (CRST p. 108): $P_1,P_2$ are induced paths and $Q_1,Q_2$ induced antipaths, with ends $a_i,b_i$ of $P_i$ and $x_j,y_j$ of $Q_j$ given by the list orientation. Let $K$ be the subgraph induced on $V(P_1)\cup V(P_2)\cup V(Q_1)\cup V(Q_2)$. Assume that no $K_4$-enlargement appears in $G$ or in $\overline G$, and that there is no overshadowed appearance of $K_4$ in $G$ or in $\overline G$. Let $F\subseteq V(G)\setminus V(K)$ be connected, such that its set of attachments in $K$ is not local with respect to the knot. Assume moreover that $P_1$ and $P_2$ both have length one, and that $Q_1,Q_2$ do not both have length one.
--
--   When $P_1,P_2$ have length one, $K$ is, in $\overline G$, a degenerate appearance $L(H)$ of $K_4$ whose four triangles are $\{x_1,b_1,b_2\}$, $\{y_1,a_1,a_2\}$, $\{x_2,b_1,a_2\}$ and $\{y_2,a_1,b_2\}$. A set $S\subseteq V(K)$ **saturates** $L(H)$ in $\overline G$ when it contains at least two vertices of each of these triangles. A vertex $f\notin V(K)$ is **major** with respect to $L(H)$ in $\overline G$ when its set of non-neighbours in $K$ saturates it.
--
--   Suppose that every $f\in F$ is major with respect to $L(H)$ in $\overline G$, and that the set $X$ of vertices of $K$ with no neighbour in $F$ does not saturate $L(H)$ in $\overline G$. Then one of the four outcomes of CRST 9.3 holds:
--
--   1. some $f\in F$ has a neighbour set in $K$ that resolves the knot; or
--   2. (up to symmetry) there is a path $R$ in $F$ with ends $r_1,r_2$ such that $r_1,a_1$ have the same neighbours in $W=V(P_2)\cup V(Q_1)\cup V(Q_2)$, there are no edges between $R\setminus r_1$ and $W$, $r_2$ has a neighbour in $P_1\setminus a_1$, and there are no edges between $R\setminus r_2$ and $P_1\setminus a_1$; or
--   3. (up to symmetry) there is an odd path $R$ in $F$ with ends $r_1,r_2$ such that $r_1,a_1$ and $r_2,b_1$ have the same neighbours in $W$, the interior of $R$ has no neighbours in $W$, and the only possible edges between $R$ and $P_1$ are $r_1a_1$ and $r_2b_1$; or
--   4. there is $f\in F$ such that (up to symmetry) $f,x_1$ have the same neighbours in $V(P_1)\cup V(P_2)\cup V(Q_2)$ and $f$ is not adjacent to $y_1$.
--
--   This is the step of the proof of CRST 9.3 that applies CRST 6.1 in $\overline G$ to the anticonnected set $F$ of major vertices. Because one of $Q_1,Q_2$ has length greater than one, only the last outcome of 6.1 is possible, and it gives statement 3.
--
--   **Formalization Note** Lengths are counted in edges, so "length one" is a list of two vertices. The "up to symmetry" relabellings are those of the platform definition `UpToKnotSymmetry`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 110, Theorem 9.3, proof, paragraph after claim (2); uses 6.1 (p. 85).

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes

namespace SPGT.S9C

open StrongPerfectGraph.DoubleSplit

theorem knot_major_unsaturated {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F))
    (hP : P₁.length = 2 ∧ P₂.length = 2) (hQ : ¬ (Q₁.length = 2 ∧ Q₂.length = 2))
    (hmaj : ∀ f ∈ F, (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ¬ G.Adj f v}))))
    (hX : ¬ (∀ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V, P₁.head? = some a₁ → P₁.getLast? = some b₁ →
        P₂.head? = some a₂ → P₂.getLast? = some b₂ → Q₁.head? = some x₁ → Q₁.getLast? = some y₁ →
        Q₂.head? = some x₂ → Q₂.getLast? = some y₂ →
        ((x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (x₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (b₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})) ∧
        ((y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (y₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v}) ∨ (a₁ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v} ∧ b₂ ∈ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ ∀ f ∈ F, ¬ G.Adj f v})))) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂ := by sorry

end SPGT.S9C
