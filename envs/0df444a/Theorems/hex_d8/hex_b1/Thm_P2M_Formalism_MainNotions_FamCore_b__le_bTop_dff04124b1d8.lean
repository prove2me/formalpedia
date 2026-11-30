-- Prove2me | Theorems.hex_d8.hex_b1.Thm_P2M_Formalism_MainNotions_FamCore_b__le_bTop_dff04124b1d8
-- name    : P2M_Formalism_MainNotions_FamCore_b__le_bTop_dff04124b1d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:56:57.493395+00:00
-- url     : https://prove2.me/theorems/d8b193fc-3cdb-4539-a1a0-94b471abf66b
-- title:
--   P2 M Formalism Main Notions Fam Core b  le b Top dff04124b1d8: P2 M Formalism Main Notions Fam Core b  le b Top dff04124b1d8
-- statement:
--   The P2 M Formalism Main Notions Fam Core b  le b Top dff04124b1d8 construction uses the P2 M Formalism Main Notions Fam Core b  le b Top dff04124b1d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L163-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L163-L178

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField

theorem P2M_Formalism_MainNotions_FamCore_b__le_bTop_dff04124b1d8 {eps : ℝ} (Fm : FamCore eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    (Fm.L x i).sc.b' ≤ Fm.bTop x := by sorry

alias «Formalism».«MainNotions».«FamCore».«b'_le_bTop» := P2M_Formalism_MainNotions_FamCore_b__le_bTop_dff04124b1d8
