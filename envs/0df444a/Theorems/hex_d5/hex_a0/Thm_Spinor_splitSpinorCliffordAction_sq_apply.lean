-- Prove2me | Theorems.hex_d5.hex_a0.Thm_Spinor_splitSpinorCliffordAction_sq_apply
-- name    : Spinor.splitSpinorCliffordAction_sq_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:29.253486+00:00
-- url     : https://prove2.me/theorems/d5a0ab01-0a62-5e88-b728-9031f2fe84c2
-- title:
--   Spinor: split Spinor Clifford Action sq apply
-- statement:
--   Top-level Clifford relation on vectors for the canonical chosen-model Clifford action in
--   split rank.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2610-L2617
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2610-L2617

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.splitSpinorCliffordAction_sq_apply (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (v : V) (x : splitSpinorModule (K := K) Q) :
    splitSpinorCliffordAction (K := K) Q hQ hsplit (CliffordAlgebra.ι Q v)
        (splitSpinorCliffordAction (K := K) Q hQ hsplit (CliffordAlgebra.ι Q v) x) =
      Q v • x := by sorry
