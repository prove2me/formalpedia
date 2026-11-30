-- Prove2me | Theorems.hex_55.hex_2e.Thm_SPGT_S14_maximal_cube_decomposition
-- name    : SPGT.S14.maximal_cube_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:45.939376+00:00
-- url     : https://prove2.me/theorems/552e6d83-da1c-5447-b5a0-14a80f8cf19e
-- title:
--   A maximal cube in a graph of $F_5$ forces a decomposition
-- statement:
--   Let $G\in F_5$ (Berge, no appearance of $K_4$ in $G$ or $\overline G$, no long prism in $G$ or $\overline G$), and suppose that $G$ contains a maximal cube $(A,B,C,D)$. Then one of $G,\overline G$ admits a proper 2-join, or $G$ admits a balanced skew partition.
--
--   This is the argument of the proof of CRST 14.3 after a maximal cube has been chosen (claims (1)–(4) and the final paragraph), based on 14.1 and 14.2 applied to $G$ and $\overline G$.
--
--   **Formalization Note.** Cubes, attachments and the minor/major shapes are the definitions of `SPGT_S14_Cube`; $F_5$ and the double diamond are from `SPGT_Core`; proper 2-joins and balanced skew partitions are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 160–162, proof of Theorem 14.3

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S14

theorem maximal_cube_decomposition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) :
    IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ AdmitsBalancedSkewPartition G := by sorry

end SPGT.S14
