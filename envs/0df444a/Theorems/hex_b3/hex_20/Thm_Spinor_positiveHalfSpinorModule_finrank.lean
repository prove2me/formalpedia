-- Prove2me | Theorems.hex_b3.hex_20.Thm_Spinor_positiveHalfSpinorModule_finrank
-- name    : Spinor.positiveHalfSpinorModule_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:18.792308+00:00
-- url     : https://prove2.me/theorems/b32071bd-3443-5d00-9929-fc67bf9974c5
-- title:
--   Spinor: positive Half Spinor Module finrank
-- statement:
--   Top-level dimension formula for the canonical positive half-spin module in positive split
--   rank.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2588-L2595
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2588-L2595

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

theorem Spinor.positiveHalfSpinorModule_finrank (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) (hW : 0 < Q.wittIndex) :
    Module.finrank K (positiveHalfSpinorModule (K := K) Q) =
      2 ^ (Module.finrank K V / 2 - 1) := by sorry
