-- Prove2me | Theorems.hex_95.hex_56.Thm_Formalism_L2_SG_RowsConc_normExpSatTied_holds
-- name    : Formalism.L2.SG.RowsConc.normExpSatTied_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:45:40.034647+00:00
-- url     : https://prove2.me/theorems/9556a99d-0698-53d4-8ae1-174a2363ef5e
-- title:
--   Rows Conc: norm Exp Sat Tied holds
-- statement:
--   The Rows Conc construction uses the norm Exp Sat Tied holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DiagCLC.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DiagCLC.lean#L12-L21

import Mathlib
import Definitions.hex_8e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCL
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsConc

theorem Formalism.L2.SG.RowsConc.normExpSatTied_holds : NormExpSatTied := by sorry
