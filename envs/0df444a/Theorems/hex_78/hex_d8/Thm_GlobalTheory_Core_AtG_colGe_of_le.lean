-- Prove2me | Theorems.hex_78.hex_d8.Thm_GlobalTheory_Core_AtG_colGe_of_le
-- name    : GlobalTheory.Core.AtG.colGe_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:24:44.662244+00:00
-- url     : https://prove2.me/theorems/78d8ea1a-aae0-5079-84d9-83061abea906
-- title:
--   At G: col Ge of le
-- statement:
--   The At G construction uses the col Ge of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SumConsecutiveRanks.lean#L110-L113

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

theorem GlobalTheory.Core.AtG.colGe_of_le (w : D.what₂.places.Pl) (x : ((D.fm u).lat 0).V) {s t : ℝ} (hst : s ≤ t)
    (h : Int.ColGe D u w x t) : Int.ColGe D u w x s := by sorry
