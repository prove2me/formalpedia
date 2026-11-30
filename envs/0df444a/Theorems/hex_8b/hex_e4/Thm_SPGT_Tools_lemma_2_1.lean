-- Prove2me | Theorems.hex_8b.hex_e4.Thm_SPGT_Tools_lemma_2_1
-- name    : SPGT.Tools.lemma_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:31.938077+00:00
-- url     : https://prove2.me/theorems/8be4c2a7-3474-5efa-8103-b20d8e56d400
-- title:
--   CRST 2.1: the Roussel–Rubio lemma
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Let $P=p_1\cdots p_n$ be a path in $G\setminus X$ of odd length whose ends $p_1,p_n$ are $X$-complete. Then either
--
--   1. some edge of $P$ is $X$-complete, or
--   2. $P$ has length $\ge 5$ and $X$ contains a leap for $P$ (nonadjacent $a,b\in X$ whose only neighbours in $P$ are $p_1,p_2,p_n$ and $p_1,p_{n-1},p_n$ respectively), or
--   3. $P$ has length $3$ and there is an odd antipath joining $p_2,p_3$ with interior in $X$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 60, 2.1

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

theorem lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P) (hPX : ∀ v ∈ P, v ∉ X)
    (hodd : Odd (P.length - 1)) (u w : V) (hu : P.head? = some u) (hw : P.getLast? = some w)
    (huX : IsCompleteTo G u X) (hwX : IsCompleteTo G w X) :
    HasCompleteEdge G X P ∨
      (6 ≤ P.length ∧ ∃ a ∈ X, ∃ b ∈ X, IsLeap G P a b) ∨
      (P.length = 4 ∧ ∃ Q x y, P[1]? = some x ∧ P[2]? = some y ∧ IsPathVia Gᶜ Q x y X ∧
        Odd (Q.length - 1)) := by sorry

end SPGT.Tools
