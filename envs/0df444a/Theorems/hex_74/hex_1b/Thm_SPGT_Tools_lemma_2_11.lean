-- Prove2me | Theorems.hex_74.hex_1b.Thm_SPGT_Tools_lemma_2_11
-- name    : SPGT.Tools.lemma_2_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:36.218926+00:00
-- url     : https://prove2.me/theorems/741b01ba-efcd-5bf9-9ca2-4c9a1b0518e2
-- title:
--   CRST 2.11
-- statement:
--   Let $G$ be Berge and let $X,Y$ be disjoint nonempty anticonnected sets, complete to each other. Let $P=p_1\cdots p_n$ be a path in $G\setminus(X\cup Y)$ of even length $\ge 4$ such that $p_1$ is the unique $X$-complete vertex of $P$ and $p_1,p_n$ are the only $Y$-complete vertices of $P$. Then either some $x\in X$ is nonadjacent to all of $p_2,\dots,p_n$, or there are nonadjacent $x_1,x_2\in X$ such that $x_1$-$p_2$-$\cdots$-$p_n$-$x_2$ is a path.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 64, 2.11

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.Tools

theorem lemma_2_11 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X Y : Set V) (hXY : Disjoint X Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hX : IsConnectedSet Gᶜ X) (hY : IsConnectedSet Gᶜ Y)
    (hXYc : ∀ x ∈ X, IsCompleteTo G x Y) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (heven : Even (P.length - 1)) (h4 : 5 ≤ P.length)
    (p1 pn : V) (h1 : P.head? = some p1) (hn : P.getLast? = some pn)
    (hXc : ∀ v ∈ P, IsCompleteTo G v X ↔ v = p1)
    (hYc : ∀ v ∈ P, IsCompleteTo G v Y ↔ v = p1 ∨ v = pn) :
    (∃ x ∈ X, ∀ v ∈ P.tail, ¬ G.Adj x v) ∨
      (∃ x1 ∈ X, ∃ x2 ∈ X, ¬ G.Adj x1 x2 ∧ IsInducedPath G (x1 :: (P.tail ++ [x2]))) := by sorry

end SPGT.Tools
