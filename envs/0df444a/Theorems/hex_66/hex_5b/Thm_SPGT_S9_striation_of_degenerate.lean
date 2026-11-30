-- Prove2me | Theorems.hex_66.hex_5b.Thm_SPGT_S9_striation_of_degenerate
-- name    : SPGT.S9.striation_of_degenerate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:07.463995+00:00
-- url     : https://prove2.me/theorems/665b3a75-cdfc-54ea-8a0e-b814b43e5c2a
-- title:
--   A degenerate appearance of $K_4$ gives a striation
-- statement:
--   Let $G$ be a finite graph in which $K_4$ appears, and suppose that every appearance of $K_4$ in $G$ is degenerate. Then $G$ admits a striation: a family of strips $S_1,\dots,S_m$ and antistrips $T_1,\dots,T_n$ with $m,n\ge 2$ satisfying the conditions of CRST Section 9 (pairwise disjoint, odd rungs and antirungs, distinct strips anticomplete, distinct antistrips complete, every strip parallel or co-parallel to every antistrip, and the twist conditions).
--
--   Concretely, if $L(H)$ is a degenerate appearance, with branch vertices $a_1,a_2,a_3,a_4$ of $H$ such that $a_1a_2,a_2a_3,a_3a_4,a_4a_1$ are edges of $H$, then the line graphs of the two remaining branches $a_1\cdots a_3$ and $a_2\cdots a_4$ form two strips, and the pairs $\{a_1a_2,a_3a_4\}$ and $\{a_2a_3,a_4a_1\}$ form two antistrips with antirungs of length one. This is the step "by hypothesis it is degenerate, and hence there is a striation in $G$" of the proof of 9.6.
--
--   **Formalization Note.** Appearances use the mission's `StrongPerfectGraph.LineGraph` definitions and striations the `StrongPerfectGraph.DoubleSplit` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 117, proof of Theorem 9.6 ("By hypothesis it is degenerate, and hence there is a striation in G"), definitions of strip and striation on pp. 111-112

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

theorem striation_of_degenerate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hA : Appears (⊤ : SimpleGraph (Fin 4)) G)
    (hdeg : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G) :
    ∃ L : Striation V, IsStriation G L := by sorry

end SPGT.S9
