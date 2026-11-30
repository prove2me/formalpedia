-- Prove2me | Theorems.hex_9f.hex_f2.Thm_P2M_Auto_Distinct4_perm___a33b75a5ddbc
-- name    : P2M_Auto_Distinct4_perm___a33b75a5ddbc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:18:09.605414+00:00
-- url     : https://prove2.me/theorems/9ff27fb7-53d5-5cca-9522-6fa7335c892c
-- title:
--   P2 M Auto Distinct4 perm   a33b75a5ddbc: P2 M Auto Distinct4 perm   a33b75a5ddbc
-- statement:
--   The P2 M Auto Distinct4 perm   a33b75a5ddbc construction uses the P2 M Auto Distinct4 perm   a33b75a5ddbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L742-L743
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L742-L743

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem P2M_Auto_Distinct4_perm___a33b75a5ddbc {N : ℕ} {i j k l : Fin N} (h : Distinct4 i j k l) :
    Distinct4 i k j l := by sorry

alias «Auto».«Distinct4».«perm₂₃» := P2M_Auto_Distinct4_perm___a33b75a5ddbc
