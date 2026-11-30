-- Prove2me | Theorems.hex_a1.hex_8d.Thm_GlobalTheory_Core_AtG_colCoarse_of_colA
-- name    : GlobalTheory.Core.AtG.colCoarse_of_colA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:41.525131+00:00
-- url     : https://prove2.me/theorems/a18dd1b6-6349-5d35-ac6b-41dc02098c64
-- title:
--   At G: col Coarse of col A
-- statement:
--   The At G construction uses the col Coarse of col A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L118-L119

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

theorem GlobalTheory.Core.AtG.colCoarse_of_colA (h : ColA D EX u) : ColCoarse D EX u := by sorry
