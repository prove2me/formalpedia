-- Prove2me | Theorems.hex_78.hex_bb.Thm_GlobalTheory_Core_AtG_errF_le_errA
-- name    : GlobalTheory.Core.AtG.errF_le_errA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:35:52.18742+00:00
-- url     : https://prove2.me/theorems/78bb719f-15d1-5210-a0f5-deb3e85c3551
-- title:
--   At G: err F le err A
-- statement:
--   The At G construction uses the err F le err A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L53-L58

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

theorem GlobalTheory.Core.AtG.errF_le_errA (D : D7) : 0 ≤ errF D ∧ errF D ≤ errA D := by sorry
