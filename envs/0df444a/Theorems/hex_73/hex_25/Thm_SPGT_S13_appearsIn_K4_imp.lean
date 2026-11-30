-- Prove2me | Theorems.hex_73.hex_25.Thm_SPGT_S13_appearsIn_K4_imp
-- name    : SPGT.S13.appearsIn_K4_imp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:36.196765+00:00
-- url     : https://prove2.me/theorems/7325f2fc-2689-5b82-90b6-53f1cbd45912
-- title:
--   Bridge: a $K_4$ appearance in the mission-VI sense is a $K_4$ appearance
-- statement:
--   Let $G$ be a finite graph. If $K_4$ appears in $G$ in the sense of the mission-VI definition `StrongPerfectGraph.OddPrism.AppearsIn` (there is a bipartite subdivision $H$ of $K_4$, given by an embedding of the four branch vertices and internally disjoint tracks, whose line graph $L(H)$ is an induced subgraph of $G$), then $K_4$ appears in $G$ in the sense of `SPGT.AppearsK4` (same notion, with the subdivision presented by four branch vertices and six tracks indexed by pairs $i<j$).
--
--   Both definitions formalize the same notion of an appearance of $K_4$ (CRST, Section 5, p. 75); this lemma transports the hypothesis "no appearance of $K_4$" between the two vocabularies.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 5, p. 75 (definition of appearance)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn

namespace SPGT.S13

theorem appearsIn_K4_imp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : StrongPerfectGraph.OddPrism.AppearsIn StrongPerfectGraph.OddPrism.K4 G) :
    SPGT.AppearsK4 G := by sorry

end SPGT.S13
