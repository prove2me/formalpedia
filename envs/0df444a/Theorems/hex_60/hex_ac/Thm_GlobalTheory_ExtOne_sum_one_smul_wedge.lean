-- Prove2me | Theorems.hex_60.hex_ac.Thm_GlobalTheory_ExtOne_sum_one_smul_wedge
-- name    : GlobalTheory.ExtOne.sum_one_smul_wedge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:07.361553+00:00
-- url     : https://prove2.me/theorems/60ac152a-4a06-4546-8ab4-dcfb3f58af5c
-- title:
--   Ext One: sum one smul wedge
-- statement:
--   The Ext One construction uses the sum one smul wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L30-L32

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

theorem GlobalTheory.ExtOne.sum_one_smul_wedge {m : ℕ} (i : Fin m) (x : Ext m) :
    ∑ k, (1 : Matrix (Fin m) (Fin m) ℂ) i k • wedge k x = wedge i x := by sorry
