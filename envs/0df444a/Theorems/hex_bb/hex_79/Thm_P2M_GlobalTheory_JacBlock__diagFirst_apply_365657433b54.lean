-- Prove2me | Theorems.hex_bb.hex_79.Thm_P2M_GlobalTheory_JacBlock__diagFirst_apply_365657433b54
-- name    : P2M_GlobalTheory_JacBlock__diagFirst_apply_365657433b54
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:39.269614+00:00
-- url     : https://prove2.me/theorems/bb793677-285f-4eea-bc46-2d85e5251dab
-- title:
--   P2 M Global Theory Jac Block  diag First apply 365657433b54: P2 M Global Theory Jac Block  diag First apply 365657433b54
-- statement:
--   The P2 M Global Theory Jac Block  diag First apply 365657433b54 construction uses the P2 M Global Theory Jac Block  diag First apply 365657433b54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagFirstApply.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagFirstApply.lean#L24-L26

import Mathlib
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JacBlock₂
open scoped Matrix
variable {k : Type} [Field k]

theorem P2M_GlobalTheory_JacBlock__diagFirst_apply_365657433b54 {d : ℕ} (x : kˣ) (i j : Fin d) :
    (diagFirst (d := d) x).1 i j = if i = j then (if i.1 = 0 then (x : k) else 1) else 0 := by sorry

alias «GlobalTheory».«JacBlock₂».«diagFirst_apply» := P2M_GlobalTheory_JacBlock__diagFirst_apply_365657433b54
