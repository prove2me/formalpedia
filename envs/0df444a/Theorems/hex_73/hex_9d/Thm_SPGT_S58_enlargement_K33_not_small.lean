-- Prove2me | Theorems.hex_73.hex_9d.Thm_SPGT_S58_enlargement_K33_not_small
-- name    : SPGT.S58.enlargement_K33_not_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:40.016129+00:00
-- url     : https://prove2.me/theorems/739d1e4e-8917-5f93-b381-03cf0689e4e1
-- title:
--   A $K_{3,3}$-enlargement is neither $K_4$ nor $K_{3,3}$
-- statement:
--   Let $J'$ be a $K_{3,3}$-enlargement, i.e. a 3-connected graph having a proper subgraph that is a subdivision of $K_{3,3}$. Then $J'$ is isomorphic neither to $K_4$ nor to $K_{3,3}$.
--
--   This is the observation used, together with 5.3, in the proof of CRST 5.2 to show that no $K_{3,3}$-enlargement appears in $G$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 76, proof of 5.2 assuming 5.4

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem enlargement_K33_not_small {W' : Type*} [Fintype W'] [DecidableEq W']
    (J' : SimpleGraph W') (h : IsEnlargement K33 J') : ¬ IsK4Graph J' ∧ ¬ IsK33Graph J' := by sorry

end SPGT.S58
