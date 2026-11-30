-- Prove2me | Theorems.hex_55.hex_6c.Thm_SPGT_crst_16_3
-- name    : SPGT.crst_16_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:03.242549+00:00
-- url     : https://prove2.me/theorems/556c8bb0-fe85-59e9-b3a3-bd24f230cef1
-- title:
--   CRST 16.3: odd wheels
-- statement:
--   Let $G\in F_6$. If $G$ contains an odd wheel $(C,Y)$ — a hole $C$ of length at least six and a nonempty anticonnected set $Y$ disjoint from $C$ such that $C$ has two disjoint $Y$-complete edges and some maximal $Y$-complete subpath of $C$ has odd length — then $G$ admits a balanced skew partition.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 171, Theorem 16.3

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT

theorem crst_16_3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (hW : ContainsOddWheel G) : AdmitsBalancedSkewPartition G := by sorry

end SPGT
