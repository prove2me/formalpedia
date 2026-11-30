-- Prove2me | Theorems.hex_51.hex_72.Thm_GlobalTheory_ExtOne_wedge_single_of_lt
-- name    : GlobalTheory.ExtOne.wedge_single_of_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:56.71909+00:00
-- url     : https://prove2.me/theorems/5172de13-32d3-515a-8bf9-5e8d4e2347a0
-- title:
--   Ext One: wedge single of lt
-- statement:
--   The Ext One construction uses the wedge single of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L10-L28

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

theorem GlobalTheory.ExtOne.wedge_single_of_lt {m : ℕ} (i : Fin m) (T : Finset (Fin m)) (hT : ∀ t ∈ T, i < t) :
    wedge i (Pi.single T (1 : ℂ)) = Pi.single (insert i T) 1 := by sorry
