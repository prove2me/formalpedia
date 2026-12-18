-- Prove2me | Theorems.hex_54.hex_38.Thm_GlobalTheory_Fc_AllBundlePointProperties_row_of_all
-- name    : GlobalTheory.Fc.AllBundlePointProperties.row_of_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:59:19.013722+00:00
-- url     : https://prove2.me/theorems/54388f68-edb2-55d6-a055-5e7add75c9c8
-- title:
--   All Bundle Point Properties: row of all
-- statement:
--   The All Bundle Point Properties construction uses the row of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelPrimeColumnValuationsAtBundlePoints.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelPrimeColumnValuationsAtBundlePoints.lean#L37-L39

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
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
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.AllBundlePointProperties
open GlobalTheory.Fc

theorem GlobalTheory.Fc.AllBundlePointProperties.row_of_all {Bd : BdT} {Q : V4.Slot} {Lk : LkT Bd} (h : Row Q Lk fun 𝒜 _ => All 𝒜) :
    LevelPrimeColumnValuationsAtBundlePoints Q Lk ∧ ArithmeticConditionAtBundlePoints Q Lk := by sorry
