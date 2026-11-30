-- Prove2me | Theorems.hex_bf.hex_46.Thm_P2M_Auto_distSum_eq_pairing__f8b9efea283b
-- name    : P2M_Auto_distSum_eq_pairing__f8b9efea283b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:01.700162+00:00
-- url     : https://prove2.me/theorems/bf46762a-3f4b-535a-bc66-4d438cb99d12
-- title:
--   P2 M Auto dist Sum eq pairing  f8b9efea283b: P2 M Auto dist Sum eq pairing  f8b9efea283b
-- statement:
--   Reindexing turns the distinct-quadruple sum into the third pairing.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L820-L831
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L820-L831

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

theorem P2M_Auto_distSum_eq_pairing__f8b9efea283b {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    distSum f x = ∑ i, ∑ j, ∑ k, ∑ l,
      if Distinct4 i j k l then symForm f i l x * symForm f j k x else 0 := by sorry

alias «Auto».«distSum_eq_pairing₃» := P2M_Auto_distSum_eq_pairing__f8b9efea283b
