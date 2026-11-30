-- Prove2me | Theorems.hex_92.hex_f3.Thm_SPGT_Tools_lemma_4_4
-- name    : SPGT.Tools.lemma_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:35.72133+00:00
-- url     : https://prove2.me/theorems/92f38a6f-061b-5230-b09d-6b9b85983977
-- title:
--   CRST 4.4
-- statement:
--   Let $(A,B)$ be a skew partition of a Berge graph $G$. Then either $(A,B)$ is loose or balanced, or $(A',B')$ is a path pair for every component $A'$ of $A$ and every anticomponent $B'$ of $B$, or $(A',B')$ is an antipath pair for every such $A',B'$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 70, 4.4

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

theorem lemma_4_4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (A B : Set V) (hAB : IsSkewPartition G A B) :
    (IsLoose G A B ∨ IsBalanced G A B) ∨
      (∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → IsPathPair G C D) ∨
      (∀ C D, IsComponentOf G A C → IsComponentOf Gᶜ B D → IsAntipathPair G C D) := by sorry

end SPGT.Tools
