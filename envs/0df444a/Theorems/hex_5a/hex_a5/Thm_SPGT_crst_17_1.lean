-- Prove2me | Theorems.hex_5a.hex_a5.Thm_SPGT_crst_17_1
-- name    : SPGT.crst_17_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:02.205468+00:00
-- url     : https://prove2.me/theorems/5aa5f611-bf4c-5370-9f4b-cc59c27e9b2a
-- title:
--   CRST 17.1: catching a triangle
-- statement:
--   Let $G\in F_7$, let $A=\{a_1,a_2,a_3\}$ be a triangle of $G$, and let $F\subseteq V(G)\setminus A$ catch $A$, i.e. $F$ is connected and each $a_i$ has a neighbour in $F$. Then either $F$ contains a reflection of $A$ (a triangle $\{b_1,b_2,b_3\}\subseteq F$ such that $a_ib_j$ is an edge exactly when $i=j$), or some vertex of $F$ has at least two neighbours in $A$.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 174, Theorem 17.1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT

theorem crst_17_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F7 G) (a : Fin 3 → V) (ha : ∀ i j, i ≠ j → G.Adj (a i) (a j)) (F : Set V)
    (hFc : IsConnectedSet G F) (hFa : ∀ i, a i ∉ F) (hcatch : ∀ i, ∃ f ∈ F, G.Adj (a i) f) :
    (∃ b : Fin 3 → V, (∀ i, b i ∈ F) ∧ (∀ i j, i ≠ j → G.Adj (b i) (b j)) ∧
        ∀ i j, (G.Adj (a i) (b j) ↔ i = j)) ∨
      ∃ f ∈ F, ∃ i j, i ≠ j ∧ G.Adj f (a i) ∧ G.Adj f (a j) := by sorry

end SPGT
