-- Prove2me | Theorems.hex_d0.hex_fd.Thm_SPGT_Tools_bsp_compl
-- name    : SPGT.Tools.bsp_compl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:29.231067+00:00
-- url     : https://prove2.me/theorems/d0fd307f-08a4-5671-b8a0-747d0986dd30
-- title:
--   Balanced skew partitions are self-complementary
-- statement:
--   A graph $G$ admits a balanced skew partition if and only if $\overline G$ does: $(A,B)$ is a balanced skew partition of $G$ iff $(B,A)$ is a balanced skew partition of $\overline G$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 54 (definitions of skew partition and balanced pair)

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

theorem bsp_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    AdmitsBalancedSkewPartition Gᶜ ↔ AdmitsBalancedSkewPartition G := by sorry

end SPGT.Tools
