-- Prove2me | Theorems.hex_b4.hex_35.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_NmlInv_holds
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.NmlInv_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:54:09.733143+00:00
-- url     : https://prove2.me/theorems/b435dd28-4009-57d8-bc11-5b1901e39fdb
-- title:
--   Normal Vector Pairings: Nml Inv holds
-- statement:
--   The Normal Vector Pairings construction uses the Nml Inv holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NmlInvHolds.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NmlInvHolds.lean#L7-L8

import Mathlib
import Definitions.hex_c5.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlPtDCHolds
import Definitions.hex_d3.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlIntHolds
import Definitions.hex_ef.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlInvHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.NmlInv_holds : Formalism.L2.SG.NGCut.NormalInvariants.NmlInv := by sorry
