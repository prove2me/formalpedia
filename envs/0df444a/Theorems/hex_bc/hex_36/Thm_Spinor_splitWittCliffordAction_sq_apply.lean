-- Prove2me | Theorems.hex_bc.hex_36.Thm_Spinor_splitWittCliffordAction_sq_apply
-- name    : Spinor.splitWittCliffordAction_sq_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:46.131441+00:00
-- url     : https://prove2.me/theorems/bc363874-c88e-592c-9237-49fe98b54c1c
-- title:
--   Spinor: split Witt Clifford Action sq apply
-- statement:
--   The split-rank canonical Witt-model Clifford action satisfies the Clifford relation on
--   vectors.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1940-L1947
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1940-L1947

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

theorem Spinor.splitWittCliffordAction_sq_apply (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (v : V) (x : WittExteriorModel (K := K) Q) :
    splitWittCliffordAction (K := K) Q hQ hsplit (CliffordAlgebra.ι Q v)
        (splitWittCliffordAction (K := K) Q hQ hsplit (CliffordAlgebra.ι Q v) x) =
      Q v • x := by sorry
