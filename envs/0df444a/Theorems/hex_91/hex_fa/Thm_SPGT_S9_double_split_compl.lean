-- Prove2me | Theorems.hex_91.hex_fa.Thm_SPGT_S9_double_split_compl
-- name    : SPGT.S9.double_split_compl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:04.108955+00:00
-- url     : https://prove2.me/theorems/91fae2da-a574-5c16-a0b5-fea30e4bcd8f
-- title:
--   The complement of a double split graph is double split
-- statement:
--   Let $G$ be a finite graph. If the complement $\overline G$ is a double split graph, then $G$ is a double split graph.
--
--   CRST remark that the class of double split graphs is closed under taking complements (Section 1): exchanging the matched pairs $\{a_i,b_i\}$ with the antimatched pairs $\{c_j,d_j\}$ and complementing preserves the defining structure.
--
--   **Formalization Note.** Double split graphs are the mission's `StrongPerfectGraph.Main.IsDoubleSplit`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, Section 1, p. 53 (definition of double split graph and remark that the complement of a double split graph is double split)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

namespace SPGT.S9

theorem double_split_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : IsDoubleSplit Gᶜ) : IsDoubleSplit G := by sorry

end SPGT.S9
