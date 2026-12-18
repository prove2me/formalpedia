-- Prove2me | Theorems.hex_51.hex_8c.Thm_GlobalTheory_Fc_PeriodEntriesOverColumns_row_all
-- name    : GlobalTheory.Fc.PeriodEntriesOverColumns.row_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:02:11.542832+00:00
-- url     : https://prove2.me/theorems/518cd3aa-eaf7-5fef-b735-d3ceb3c5e29e
-- title:
--   Period Entries Over Columns: row all
-- statement:
--   The Period Entries Over Columns construction uses the row all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ReferenceChainEvaluationAtBundlePoints.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ReferenceChainEvaluationAtBundlePoints.lean#L50-L54

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem.Top
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.PeriodEntriesOverColumns
open GlobalTheory.Fc

theorem GlobalTheory.Fc.PeriodEntriesOverColumns.row_all {Bd : BdT} {Q : V4.Slot} {Lk : LkT Bd}
    (aPt0 : ReferenceChainEvaluationAtBundlePoints Q Lk) (aPtTw : TwistedPointAtBundlePoints Q Lk) (aPer0 : PeriodAtZeroAtBundlePoints Q Lk) (aPerTw : TwistedPeriodAtBundlePoints Q Lk) (tie : Row_tie Q Lk) :
    Row Q Lk fun 𝒜 _ => All 𝒜 := by sorry
