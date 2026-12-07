-- Prove2me | Theorems.hex_9f.hex_0f.Thm_Formalism_L2_SG_Pf_BlockCounting_lt_of_bk_lt
-- name    : Formalism.L2.SG.Pf.BlockCounting.lt_of_bk_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:42.733009+00:00
-- url     : https://prove2.me/theorems/9f0feab8-ac0d-512b-946a-c20c15dc2c7e
-- title:
--   Block Counting: lt of bk lt
-- statement:
--   The Block Counting construction uses the lt of bk lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BlockCounting.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BlockCounting.lean#L43-L46

import Definitions.hex_99.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockRetr
import Definitions.hex_f4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ToCellSurj
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_36.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockCounting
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockCounting
open Formalism.MainNotions.S Formalism.DoubleCosetMeasures Formalism.DoubleCosetMeasures.P.Phase
variable {R : Type} [CommRing R] {n : ℕ} (a : Loc.Pt R n)

theorem Formalism.L2.SG.Pf.BlockCounting.lt_of_bk_lt {i j : Fin n} (h : bk a i < bk a j) : i < j := by sorry
