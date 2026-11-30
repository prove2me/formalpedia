-- Prove2me | Theorems.hex_b1.hex_fa.Thm_Spinor_wittCliffordAction_injective
-- name    : Spinor.wittCliffordAction_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:44.396047+00:00
-- url     : https://prove2.me/theorems/b1fa60fb-2856-54ef-acda-0acf0b9c82f3
-- title:
--   Spinor: witt Clifford Action injective
-- statement:
--   The transported Clifford action on the canonical Witt model is faithful.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1620-L1624
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1620-L1624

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

theorem Spinor.wittCliffordAction_injective (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Function.Injective (wittCliffordAction (K := K) Q e) := by sorry
