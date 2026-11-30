-- Prove2me | Theorems.hex_4f.hex_d9.Thm_GlobalTheory_Core_AtG_errStep_le_errF
-- name    : GlobalTheory.Core.AtG.errStep_le_errF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:35:54.234582+00:00
-- url     : https://prove2.me/theorems/4fd9d7af-9ece-52d3-b4b6-f0dee27192ee
-- title:
--   At G: err Step le err F
-- statement:
--   The At G construction uses the err Step le err F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L79-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L79-L108

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PsiGeOn
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SumConsecutiveRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable (D : D7) (EX : ErrX D) (u : D.what₂.Word)

theorem GlobalTheory.Core.AtG.errStep_le_errF (D : D7) : errStep D ≤ errF D := by sorry
