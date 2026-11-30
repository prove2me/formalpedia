-- Prove2me | Theorems.hex_b3.hex_72.Thm_SPGT_S9D_knot_attachments_b
-- name    : SPGT.S9D.knot_attachments_b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:34.152364+00:00
-- url     : https://prove2.me/theorems/b372b12d-9f0c-54bf-b827-cb54088a9a19
-- title:
--   Knot attachments (CRST 9.3) with corrected outcome 4
-- statement:
--   **Knot attachment theorem (9.3), with corrected outcome 4.**
--
--   Let $G$ be a Berge graph and $(P_1,P_2,Q_1,Q_2)$ a knot in $G$ inducing the subgraph $K$; $a_i,b_i$ are the ends of the path $P_i$ and $x_j,y_j$ the ends of the antipath $Q_j$. Suppose that no $K_4$-enlargement appears in $G$ or in $\overline G$, and that there is no overshadowed appearance of $K_4$ in $G$ or in $\overline G$. Let $F\subseteq V(G)\setminus V(K)$ be connected, and suppose its set of attachments in $V(K)$ is not local with respect to the knot. Then one of the following holds.
--
--   1. Some $f\in F$ has a neighbour set in $V(K)$ that resolves the knot.
--   2. Up to the symmetries of the knot, there is a path $R$ in $F$ with ends $r_1,r_2$ such that $r_1$ and $a_1$ have the same neighbours in $W=V(P_2)\cup V(Q_1)\cup V(Q_2)$, there are no edges between $V(R)\setminus\{r_1\}$ and $W$, $r_2$ has a neighbour in $V(P_1)\setminus\{a_1\}$, and there are no edges between $V(R)\setminus\{r_2\}$ and $V(P_1)\setminus\{a_1\}$.
--   3. Up to symmetry, there is an odd path $R$ in $F$ with ends $r_1,r_2$ such that $r_1,a_1$ have the same neighbours in $W$, so do $r_2,b_1$, the interior of $R$ has no neighbours in $W$, and the only edges between $V(R)$ and $V(P_1)$ are among $r_1a_1$ and $r_2b_1$.
--   4. (corrected) Up to symmetry, there is $f\in F$ such that $f$ and $x_1$ have the same neighbours in $V(P_1)\cup V(P_2)\cup V(Q_2)$ and $f$ has a non-neighbour in $V(Q_1)\setminus\{x_1\}$.
--
--   The published statement 4 asks instead that $f$ be non-adjacent to $y_1$. That version is false when $Q_1$ has more than one edge: there is an 11-vertex Berge counterexample with $Q_1$ of three edges and $F$ a single vertex. The gap is claim (2) on p. 110, where theorem 5.8.2(a) in $\overline G$ yields only a non-neighbour of $f$ in $V(Q_1)\setminus\{x_1\}$. The corrected statement is what that proof establishes, and when $Q_1$ has one edge it coincides with the published one.
--
--   **Formalization Note.** Outcomes 2 and 3 and the symmetry are the captain's `KnotOutcome2`, `KnotOutcome3`, `UpToKnotSymmetry`; outcome 4 is the definition `SPGT_S9D_KnotOutcome4b`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, pp. 109-111, Theorem 9.3 (statement 4 corrected per claim (2), p. 110)

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Definitions.hex_7e.hex_93.Def_SPGT_S9D_KnotOutcome4b
open StrongPerfectGraph.DoubleSplit

namespace SPGT.S9D
theorem knot_attachments_b {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F) (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ Q₁ Q₂) F)) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4b G A B C D F) P₁ P₂ Q₁ Q₂ := by sorry
end SPGT.S9D
