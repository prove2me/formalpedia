-- Prove2me | Theorems.hex_95.hex_39.Thm_P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
-- name    : P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:00.971814+00:00
-- url     : https://prove2.me/theorems/9539c529-8987-5c2f-b458-9d9aa9d1246f
-- title:
--   P2 M Spinor witt Clifford Action apply   ee1bcc6ac502: P2 M Spinor witt Clifford Action apply   ee1bcc6ac502
-- statement:
--   The transported Clifford action on the Witt model satisfies the vector formula.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1601-L1607
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1601-L1607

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

theorem P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502 (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (v : V) (x : WittExteriorModel (K := K) Q) :
    wittCliffordAction (K := K) Q e (CliffordAlgebra.ι Q v) x =
      splitGeneratorAction (K := K) Q.wittSubspace (e v) x := by sorry

alias «Spinor».«wittCliffordAction_apply_ι» := P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
