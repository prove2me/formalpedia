-- Prove2me | Theorems.hex_86.hex_34.Thm_SPGT_Tools_lemma_4_3
-- name    : SPGT.Tools.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:35.067711+00:00
-- url     : https://prove2.me/theorems/8634f84d-80df-5453-8cb3-29cf93dcfbcf
-- title:
--   CRST 4.3
-- statement:
--   Let $(A,B)$ be a skew partition of a Berge graph $G$. If either two vertices $u,v\in B$ are joined both by an odd path and by an even path with interior in $A$, or two vertices $u,v\in A$ are joined both by an odd antipath and by an even antipath with interior in $B$, then $(A,B)$ is loose, and therefore $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 69, 4.3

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

theorem lemma_4_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V) (hAB : IsSkewPartition G A B)
    (h : (∃ u ∈ B, ∃ v ∈ B, ∃ P Q, IsPathVia G P u v A ∧ IsPathVia G Q u v A ∧
          Odd (P.length - 1) ∧ Even (Q.length - 1)) ∨
        (∃ u ∈ A, ∃ v ∈ A, ∃ P Q, IsPathVia Gᶜ P u v B ∧ IsPathVia Gᶜ Q u v B ∧
          Odd (P.length - 1) ∧ Even (Q.length - 1))) :
    IsLoose G A B ∧ AdmitsBalancedSkewPartition G := by sorry

end SPGT.Tools
