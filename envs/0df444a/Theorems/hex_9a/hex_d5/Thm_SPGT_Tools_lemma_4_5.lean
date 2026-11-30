-- Prove2me | Theorems.hex_9a.hex_d5.Thm_SPGT_Tools_lemma_4_5
-- name    : SPGT.Tools.lemma_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:36.710149+00:00
-- url     : https://prove2.me/theorems/9ad5ece9-011a-5331-b1d0-7560ca70036b
-- title:
--   CRST 4.5
-- statement:
--   Let $G$ be Berge and let $V(G)$ be partitioned into four nonempty sets $X,Y,L,R$ such that there are no edges between $L$ and $R$ and $X$ is complete to $Y$. If some vertex of $X\cup Y$ has no neighbours in $L$ or no neighbours in $R$, or some vertex of $L\cup R$ is complete to $X$ or to $Y$, or $(L,Y)$ is balanced, then $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 70, 4.5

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

theorem lemma_4_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X Y L R : Set V)
    (hXn : X.Nonempty) (hYn : Y.Nonempty) (hLn : L.Nonempty) (hRn : R.Nonempty)
    (hcover : X ∪ Y ∪ L ∪ R = Set.univ) (hXY : Disjoint X Y) (hXL : Disjoint X L)
    (hXR : Disjoint X R) (hYL : Disjoint Y L) (hYR : Disjoint Y R) (hLR : Disjoint L R)
    (hLRe : ∀ l ∈ L, ∀ r ∈ R, ¬ G.Adj l r) (hXYc : ∀ x ∈ X, IsCompleteTo G x Y)
    (h : (∃ v ∈ X ∪ Y, IsAnticompleteTo G v L ∨ IsAnticompleteTo G v R) ∨
      (∃ v ∈ L ∪ R, IsCompleteTo G v X ∨ IsCompleteTo G v Y) ∨ IsBalanced G L Y) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.Tools
