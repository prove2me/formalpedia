-- Prove2me | Theorems.hex_72.hex_20.Thm_GlobalTheory_EX_DQ_Model_used_muTw
-- name    : GlobalTheory.EX.DQ.Model.used_muTw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:26:59.720789+00:00
-- url     : https://prove2.me/theorems/72206cbe-f223-507f-989f-db529bd05dff
-- title:
--   Model: used mu Tw
-- statement:
--   The Model construction uses the used mu Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotMtStableOfFree.lean#L168-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/NotMtStableOfFree.lean#L168-L168

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField

theorem GlobalTheory.EX.DQ.Model.used_muTw {D : D7} (h : TupUsedAt D) (w) : DV.Used D (D.what₂.muTw w) := by sorry
