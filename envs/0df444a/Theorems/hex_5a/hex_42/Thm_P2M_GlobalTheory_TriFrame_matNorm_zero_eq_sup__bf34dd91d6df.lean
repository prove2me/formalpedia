-- Prove2me | Theorems.hex_5a.hex_42.Thm_P2M_GlobalTheory_TriFrame_matNorm_zero_eq_sup__bf34dd91d6df
-- name    : P2M_GlobalTheory_TriFrame_matNorm_zero_eq_sup__bf34dd91d6df
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:41:45.038852+00:00
-- url     : https://prove2.me/theorems/5a4289c4-8f6e-5cdd-9ec2-c631ef61aa5b
-- title:
--   P2 M Global Theory Tri Frame mat Norm zero eq sup  bf34dd91d6df: P2 M Global Theory Tri Frame mat Norm zero eq sup  bf34dd91d6df
-- statement:
--   The P2 M Global Theory Tri Frame mat Norm zero eq sup  bf34dd91d6df construction uses the P2 M Global Theory Tri Frame mat Norm zero eq sup  bf34dd91d6df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormFirstColumn.lean#L10-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormFirstColumn.lean#L10-L51

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_ec.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormFirstColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.TriFrame
open GlobalTheory GlobalTheory.TriFrame

theorem P2M_GlobalTheory_TriFrame_matNorm_zero_eq_sup__bf34dd91d6df {C : Type} [NontriviallyNormedField C] {r : ℕ}
    (N : Matrix (Fin (r+1)) (Fin (r+1)) C) :
    matNorm N 0 = Finset.univ.sup' Finset.univ_nonempty (fun l => ‖N l 0‖) := by sorry

alias «GlobalTheory».«TriFrame».«matNorm_zero_eq_sup'» := P2M_GlobalTheory_TriFrame_matNorm_zero_eq_sup__bf34dd91d6df
