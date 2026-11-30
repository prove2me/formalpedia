-- Prove2me | Theorems.hex_8c.hex_c2.Thm_Auto_pairingSum_of_sorted
-- name    : Auto.pairingSum_of_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:14:11.835392+00:00
-- url     : https://prove2.me/theorems/8cc2016b-c462-5979-be6d-2f6b891b0456
-- title:
--   Auto: pairing Sum of sorted
-- statement:
--   On a sorted quadruple the pairing sum is the real part of the two nonalternating
--   products, by the quartic identity.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L663-L671
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L663-L671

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

theorem Auto.pairingSum_of_sorted {N : ℕ} (f : Fin N → α → ℂ) {i j k l : Fin N}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (x : α) :
    pairingSum f i j k l x
      = (f i x * f l x * conj (f j x * f k x)
          - f i x * f j x * conj (f k x * f l x)).re := by sorry
