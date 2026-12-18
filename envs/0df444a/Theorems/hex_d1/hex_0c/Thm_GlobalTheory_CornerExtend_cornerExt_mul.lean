-- Prove2me | Theorems.hex_d1.hex_0c.Thm_GlobalTheory_CornerExtend_cornerExt_mul
-- name    : GlobalTheory.CornerExtend.cornerExt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:47.202606+00:00
-- url     : https://prove2.me/theorems/d10c19e7-fef7-54a4-b83c-ace91c618828
-- title:
--   Corner Extend: corner Ext mul
-- statement:
--   The Corner Extend construction uses the corner Ext mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularBlockForm.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularBlockForm.lean#L13-L17

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_46.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularBlockForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TriFrame
open GlobalTheory GlobalTheory.CornerExtend

theorem GlobalTheory.CornerExtend.cornerExt_mul {R : Type} [CommRing R] {r : ℕ} (A B : Matrix (Fin r) (Fin r) R) :
    cornerExt A * cornerExt B = cornerExt (A * B) := by sorry
