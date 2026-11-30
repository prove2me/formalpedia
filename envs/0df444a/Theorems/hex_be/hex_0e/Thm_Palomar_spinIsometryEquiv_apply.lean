-- Prove2me | Theorems.hex_be.hex_0e.Thm_Palomar_spinIsometryEquiv_apply
-- name    : Palomar.spinIsometryEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T09:36:51.844082+00:00
-- url     : https://prove2.me/theorems/be0e35a2-cd0d-5811-9c34-8ba3878851a3
-- title:
--   Palomar: spin Isometry Equiv apply
-- statement:
--   The Palomar construction uses the spin Isometry Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Solution.lean#L144-L145
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Solution.lean#L144-L145

import Definitions.hex_de.hex_1f.Def_Spinor
import Definitions.hex_79.hex_a6.Def_Spinor_Solution
set_option autoImplicit false
open Palomar
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)]

theorem Palomar.spinIsometryEquiv_apply (x : spinGroup Q) (m : V) :
    spinIsometryEquiv Q x m = spinLinearEquiv Q x m := by sorry

attribute [defeq] Palomar.spinIsometryEquiv_apply
