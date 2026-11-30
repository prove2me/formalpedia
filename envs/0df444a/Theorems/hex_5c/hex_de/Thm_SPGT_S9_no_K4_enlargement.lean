-- Prove2me | Theorems.hex_5c.hex_de.Thm_SPGT_S9_no_K4_enlargement
-- name    : SPGT.S9.no_K4_enlargement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:04.453762+00:00
-- url     : https://prove2.me/theorems/5cdeb6e9-39b1-5b3c-972c-5131a46648fe
-- title:
--   No enlargement of $K_4$ appears when all $K_4$ appearances are degenerate
-- statement:
--   Let $G$ be a finite graph such that every appearance of $K_4$ in $G$ and in its complement $\overline G$ is degenerate, and such that $L(K_{3,3})$ is not isomorphic to an induced subgraph of $G$. Then no enlargement of $K_4$ appears in $G$ or in $\overline G$:
--
--   $$\neg\,\exists J'\ (J' \text{ an enlargement of } K_4,\ J' \text{ appears in } G) \quad\text{and}\quad \neg\,\exists J'\ (J' \text{ an enlargement of } K_4,\ J' \text{ appears in } \overline G).$$
--
--   This is the first step of the proof of 9.6 in CRST: by 5.3, every 3-connected enlargement of $K_4$ other than $K_4$ that appears contains a nondegenerate appearance of $K_4$ or of $K_{3,3}$, and since $L(K_{3,3})$ is self-complementary the hypothesis on $G$ excludes it from $\overline G$ as well.
--
--   **Formalization Note.** Enlargements and appearances use the mission's `StrongPerfectGraph.LineGraph` definitions; the hypothesis on $L(K_{3,3})$ is the nonexistence of an induced embedding.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 116, proof of Theorem 9.6 (first paragraph), using Theorem 5.3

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

theorem no_K4_enlargement {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h1 : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G)
    (h2 : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hK33 : IsEmpty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ↪g G)) :
    ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ := by sorry

end SPGT.S9
