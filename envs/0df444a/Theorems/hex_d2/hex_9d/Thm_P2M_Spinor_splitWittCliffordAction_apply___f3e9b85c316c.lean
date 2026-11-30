-- Prove2me | Theorems.hex_d2.hex_9d.Thm_P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
-- name    : P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:43.34085+00:00
-- url     : https://prove2.me/theorems/d29d4f91-4dde-565e-9008-4b4145526133
-- title:
--   P2 M Spinor split Witt Clifford Action apply   f3e9b85c316c: P2 M Spinor split Witt Clifford Action apply   f3e9b85c316c
-- statement:
--   The split-rank canonical Witt-model Clifford action satisfies the vector formula.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1929-L1936
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1929-L1936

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

theorem P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (v : V) (x : WittExteriorModel (K := K) Q) :
    splitWittCliffordAction (K := K) Q hQ hsplit (CliffordAlgebra.ι Q v) x =
      splitGeneratorAction (K := K) Q.wittSubspace
        ((splitWittPresentation (K := K) Q hQ hsplit).iso v) x := by sorry

alias «Spinor».«splitWittCliffordAction_apply_ι» := P2M_Spinor_splitWittCliffordAction_apply___f3e9b85c316c
