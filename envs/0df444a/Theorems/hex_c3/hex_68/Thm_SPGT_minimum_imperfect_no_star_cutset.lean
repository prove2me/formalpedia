-- Prove2me | Theorems.hex_c3.hex_68.Thm_SPGT_minimum_imperfect_no_star_cutset
-- name    : SPGT.minimum_imperfect_no_star_cutset
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:01.567483+00:00
-- url     : https://prove2.me/theorems/c36843c9-8d37-522f-b980-17576d1b949e
-- title:
--   A minimum imperfect graph has no star cutset
-- statement:
--   Let $G$ be a minimum imperfect graph, that is, a Berge graph that is not perfect, such that every Berge graph with fewer vertices is perfect. Then $G$ admits no star cutset: there is no set $C\subseteq V(G)$ containing a vertex adjacent to all other vertices of $C$ such that $V(G)\setminus C$ is disconnected.
--
--   This is Chvátal's star cutset lemma (V. Chvátal, Star-cutsets and perfect graphs, JCTB 39 (1985)), cited as [6] in CRST and as [2] in Chudnovsky–Seymour.
--
--   **Formalization Note.** Graphs are `SimpleGraph V` on a finite type; the vocabulary (M-join, prisms, double diamond, odd wheel, appearances of $K_4$, classes $F_1,\dots,F_7$) is the definition file `SPGT_Core`; Berge, perfect, basic, proper 2-join and balanced skew partition are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Seymour, Even pairs in Berge graphs, J. Combin. Theory Ser. B 99 (2009) 370-377, https://web.math.princeton.edu/~pds/papers/evenpairs/paper.pdf, proof of 1.1 (citing Chvátal, Star-cutsets and perfect graphs, J. Combin. Theory Ser. B 39 (1985) 189–199); Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 56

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

theorem minimum_imperfect_no_star_cutset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) : ¬ AdmitsStarCutset G := by sorry

end SPGT
