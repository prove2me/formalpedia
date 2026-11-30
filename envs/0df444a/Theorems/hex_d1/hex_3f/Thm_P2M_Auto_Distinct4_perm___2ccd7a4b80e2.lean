-- Prove2me | Theorems.hex_d1.hex_3f.Thm_P2M_Auto_Distinct4_perm___2ccd7a4b80e2
-- name    : P2M_Auto_Distinct4_perm___2ccd7a4b80e2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:18:16.446193+00:00
-- url     : https://prove2.me/theorems/d13f2924-27ab-5583-81ad-9ceb9ec8c96b
-- title:
--   P2 M Auto Distinct4 perm   2ccd7a4b80e2: P2 M Auto Distinct4 perm   2ccd7a4b80e2
-- statement:
--   The P2 M Auto Distinct4 perm   2ccd7a4b80e2 construction uses the P2 M Auto Distinct4 perm   2ccd7a4b80e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L745-L747
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L745-L747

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

theorem P2M_Auto_Distinct4_perm___2ccd7a4b80e2 {N : ℕ} {i j k l : Fin N} (h : Distinct4 i j k l) :
    Distinct4 i l k j := by sorry

alias «Auto».«Distinct4».«perm₂₄» := P2M_Auto_Distinct4_perm___2ccd7a4b80e2
