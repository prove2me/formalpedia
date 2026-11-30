-- Prove2me | Theorems.hex_6b.hex_b9.Thm_SPGT_crst_9_6
-- name    : SPGT.crst_9_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:03.16279+00:00
-- url     : https://prove2.me/theorems/6bb9f3c5-bfee-516e-b3aa-1fe1b87114f4
-- title:
--   CRST 9.6: degenerate appearances of $K_4$ and double split graphs
-- statement:
--   Let $G$ be a Berge graph such that every appearance of $K_4$ in $G$ and in $\overline G$ is degenerate, and $L(K_{3,3})$ is not an induced subgraph of $G$. Then either $G$ is a double split graph, or $G$ admits a balanced skew partition, or one of $G,\overline G$ admits a proper 2-join, or there is no appearance of $K_4$ in either $G$ or $\overline G$.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 116, Theorem 9.6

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

theorem crst_9_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (h1 : ¬ AppearsK4Nondegenerate G) (h2 : ¬ AppearsK4Nondegenerate Gᶜ)
    (h3 : ¬ ContainsLK33 G) :
    IsDoubleSplit G ∨ AdmitsBalancedSkewPartition G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨
      (¬ AppearsK4 G ∧ ¬ AppearsK4 Gᶜ) := by sorry

end SPGT
