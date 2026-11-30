-- Prove2me | Theorems.hex_90.hex_40.Thm_Spinor_finrank_eq_twice_finrank_of_hyperbolic
-- name    : Spinor.finrank_eq_twice_finrank_of_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:44.182354+00:00
-- url     : https://prove2.me/theorems/904000c7-0091-5dd3-a3ae-6763148600c6
-- title:
--   Spinor: finrank eq twice finrank of hyperbolic
-- statement:
--   An explicitly hyperbolic quadratic space has twice the dimension of the chosen isotropic model.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2810-L2817
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2810-L2817

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]

theorem Spinor.finrank_eq_twice_finrank_of_hyperbolic
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module.finrank K V = 2 * Module.finrank K W := by sorry
