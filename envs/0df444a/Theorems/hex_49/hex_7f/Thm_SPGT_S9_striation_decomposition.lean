-- Prove2me | Theorems.hex_49.hex_7f.Thm_SPGT_S9_striation_decomposition
-- name    : SPGT.S9.striation_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:05.132333+00:00
-- url     : https://prove2.me/theorems/497f89d1-0b99-5a92-978e-fcedfc998ea0
-- title:
--   A maximal striation gives a double split graph or a decomposition
-- statement:
--   Let $G$ be a Berge graph such that no enlargement of $K_4$ appears in $G$ or $\overline G$ and no appearance of $K_4$ in $G$ or $\overline G$ is overshadowed. Let $L$ be a maximal striation of $G$. Then either
--
--   1. $G$ is a double split graph, or
--   2. $G$ admits a balanced skew partition, or
--   3. $G$ admits a proper 2-join, or
--   4. $\overline G$ admits a proper 2-join.
--
--   This is the concluding argument of the proof of CRST 9.6: by 9.4 every vertex outside the striation is local; 9.5 (applied in $G$ and in $\overline G$) controls the sets $X,Y,Z$, and unless they are empty one finds a 2-join or a balanced skew partition, while if they are empty $G$ is a double split graph.
--
--   **Formalization Note.** All notions are the mission's `StrongPerfectGraph.Main`, `LineGraph` and `DoubleSplit` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, pp. 116-118, proof of Theorem 9.6 (after the choice of a maximal striation)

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

theorem striation_decomposition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L) :
    IsDoubleSplit G ∨ AdmitsBalancedSkewPartition G ∨ IsProperTwoJoin G ∨
      IsProperTwoJoin Gᶜ := by sorry

end SPGT.S9
