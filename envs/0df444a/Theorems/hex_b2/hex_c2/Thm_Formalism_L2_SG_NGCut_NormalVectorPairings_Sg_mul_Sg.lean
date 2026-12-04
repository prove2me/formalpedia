-- Prove2me | Theorems.hex_b2.hex_c2.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_Sg_mul_Sg
-- name    : Formalism.L2.SG.NGCut.NormalVectorPairings.Sg_mul_Sg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:27:36.277835+00:00
-- url     : https://prove2.me/theorems/b2c252b9-4421-5c1a-9838-a65348179f85
-- title:
--   Normal Vector Pairings: Sg mul Sg
-- statement:
--   The Normal Vector Pairings construction uses the Sg mul Sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SameCell.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SameCell.lean#L18-L23

import Mathlib
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
import Definitions.hex_f6.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SameCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Module Matrix
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {K : Type*} [Field K] {r : ℕ}

theorem Formalism.L2.SG.NGCut.NormalVectorPairings.Sg_mul_Sg : (Sg r : Matrix (Fin (r + 1)) (Fin (r + 1)) K) * Sg r = 1 := by sorry
