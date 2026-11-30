-- Prove2me | Theorems.hex_79.hex_c6.Thm_Spinor_splitWittCliffordAction_injective
-- name    : Spinor.splitWittCliffordAction_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:40.052382+00:00
-- url     : https://prove2.me/theorems/79c648b5-59e7-504e-822c-7f427438a3ef
-- title:
--   Spinor: split Witt Clifford Action injective
-- statement:
--   The split-rank canonical Witt-model Clifford action is faithful.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1950-L1954
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1950-L1954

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

theorem Spinor.splitWittCliffordAction_injective (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Function.Injective (splitWittCliffordAction (K := K) Q hQ hsplit) := by sorry
