-- Prove2me | Theorems.hex_c8.hex_be.Thm_Spinor_splitSpinorCliffordAction_injective
-- name    : Spinor.splitSpinorCliffordAction_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:23.540082+00:00
-- url     : https://prove2.me/theorems/c8be649b-b289-5093-be80-10e2952d35bd
-- title:
--   Spinor: split Spinor Clifford Action injective
-- statement:
--   Top-level faithfulness of the canonical chosen-model Clifford action in split rank.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2620-L2624
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2620-L2624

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

theorem Spinor.splitSpinorCliffordAction_injective (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Function.Injective (splitSpinorCliffordAction (K := K) Q hQ hsplit) := by sorry
