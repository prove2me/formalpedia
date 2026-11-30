-- Prove2me | Theorems.hex_89.hex_7e.Thm_GlobalTheory_ExtOne_extMap_one
-- name    : GlobalTheory.ExtOne.extMap_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:08.424575+00:00
-- url     : https://prove2.me/theorems/897eedae-b082-4902-80a5-b9d52cb02dbe
-- title:
--   Ext One: ext Map one
-- statement:
--   The Ext One construction uses the ext Map one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L46-L51

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ExtOne

theorem GlobalTheory.ExtOne.extMap_one : ∀ {m : ℕ}, extMap (1 : Matrix (Fin m) (Fin m) ℂ) = ContinuousLinearMap.id ℂ (Ext m) := by sorry
