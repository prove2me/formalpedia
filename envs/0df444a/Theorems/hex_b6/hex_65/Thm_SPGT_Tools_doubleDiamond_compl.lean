-- Prove2me | Theorems.hex_b6.hex_65.Thm_SPGT_Tools_doubleDiamond_compl
-- name    : SPGT.Tools.doubleDiamond_compl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:29.217681+00:00
-- url     : https://prove2.me/theorems/b6650692-bce0-5b4a-adce-59c854d10d80
-- title:
--   The double diamond is self-complementary
-- statement:
--   $G$ contains a double diamond as an induced subgraph if and only if $\overline G$ does; this holds because the complement of the double diamond is isomorphic to the double diamond.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 69 (remark after 4.10 in the arXiv version: the double diamond is isomorphic to its complement)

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

theorem doubleDiamond_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ContainsDoubleDiamond Gᶜ ↔ ContainsDoubleDiamond G := by sorry

end SPGT.Tools
