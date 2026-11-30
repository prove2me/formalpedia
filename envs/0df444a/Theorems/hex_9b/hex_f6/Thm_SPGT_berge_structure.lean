-- Prove2me | Theorems.hex_9b.hex_f6.Thm_SPGT_berge_structure
-- name    : SPGT.berge_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:37:55.293926+00:00
-- url     : https://prove2.me/theorems/9bf6de60-b65c-5370-8f59-6a81094cb695
-- title:
--   Berge graphs: basic, decomposable, or in $F_7$ together with the complement
-- statement:
--   Let $G$ be a Berge graph. Then at least one of the following holds:
--
--   1. $G$ is basic;
--   2. $G$ admits a proper 2-join;
--   3. $\overline G$ admits a proper 2-join;
--   4. $G$ admits an M-join (proper homogeneous pair);
--   5. $G$ admits a balanced skew partition;
--   6. both $G$ and $\overline G$ belong to the class $F_7$ (no appearance of $K_4$ in $G$ or $\overline G$, no long prism in $G$ or $\overline G$, no double diamond, no odd wheel in $G$ or $\overline G$).
--
--   This combines steps 1–7 of the outline 1.8 of CRST (proved there in 5.1, 5.2, 9.6, 10.6, 13.4, 14.3, 16.3). It is the structural part of the proof of the strong perfect graph theorem that is used together with the even-pair argument of Chudnovsky–Seymour.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 59, 1.8 steps 1–7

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

theorem berge_structure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) :
    IsBasic G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ IsMJoin G ∨
      AdmitsBalancedSkewPartition G ∨ (F7 G ∧ F7 Gᶜ) := by sorry

end SPGT
