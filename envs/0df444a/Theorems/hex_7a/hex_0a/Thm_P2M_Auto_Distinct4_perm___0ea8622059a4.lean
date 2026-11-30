-- Prove2me | Theorems.hex_7a.hex_0a.Thm_P2M_Auto_Distinct4_perm___0ea8622059a4
-- name    : P2M_Auto_Distinct4_perm___0ea8622059a4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:13:28.559932+00:00
-- url     : https://prove2.me/theorems/7a0a0250-e37b-53db-be4a-cdf207e9ac03
-- title:
--   P2 M Auto Distinct4 perm   0ea8622059a4: P2 M Auto Distinct4 perm   0ea8622059a4
-- statement:
--   The P2 M Auto Distinct4 perm   0ea8622059a4 construction uses the P2 M Auto Distinct4 perm   0ea8622059a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L739-L740
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L739-L740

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

theorem P2M_Auto_Distinct4_perm___0ea8622059a4 {N : ℕ} {i j k l : Fin N} (h : Distinct4 i j k l) :
    Distinct4 j i k l := by sorry

alias «Auto».«Distinct4».«perm₁₂» := P2M_Auto_Distinct4_perm___0ea8622059a4
