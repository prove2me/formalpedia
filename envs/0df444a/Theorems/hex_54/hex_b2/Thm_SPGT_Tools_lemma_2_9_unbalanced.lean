-- Prove2me | Theorems.hex_54.hex_b2.Thm_SPGT_Tools_lemma_2_9_unbalanced
-- name    : SPGT.Tools.lemma_2_9_unbalanced
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:34.240151+00:00
-- url     : https://prove2.me/theorems/54b224ae-c2af-5daa-a9c7-3a267eb242b8
-- title:
--   CRST 2.9 (balance consequence)
-- statement:
--   Under the hypotheses of CRST 2.9 (G Berge; $X,Y$ disjoint nonempty anticonnected and complete to each other; $P=p_1\cdots p_n$ a path in $G\setminus(X\cup Y)$ of even positive length with $p_1$ the unique $X$-complete and $p_n$ the unique $Y$-complete vertex of $P$), either the pair $(V(P)\setminus\{p_1\},X)$ or the pair $(V(P)\setminus\{p_n\},Y)$ is not balanced.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 64, 2.9 (final sentence)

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

theorem lemma_2_9_unbalanced {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X Y : Set V) (hXY : Disjoint X Y)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hX : IsConnectedSet Gᶜ X) (hY : IsConnectedSet Gᶜ Y)
    (hXYc : ∀ x ∈ X, IsCompleteTo G x Y) (P : List V) (hP : IsInducedPath G P)
    (hPX : ∀ v ∈ P, v ∉ X ∧ v ∉ Y) (heven : Even (P.length - 1)) (hpos : 2 ≤ P.length)
    (p1 pn : V) (h1 : P.head? = some p1) (hn : P.getLast? = some pn)
    (hXc : ∀ v ∈ P, IsCompleteTo G v X ↔ v = p1) (hYc : ∀ v ∈ P, IsCompleteTo G v Y ↔ v = pn) :
    ¬ IsBalanced G {v | v ∈ P.tail} X ∨ ¬ IsBalanced G {v | v ∈ P.dropLast} Y := by sorry

end SPGT.Tools
