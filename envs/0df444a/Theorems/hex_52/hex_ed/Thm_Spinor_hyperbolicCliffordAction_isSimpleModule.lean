-- Prove2me | Theorems.hex_52.hex_ed.Thm_Spinor_hyperbolicCliffordAction_isSimpleModule
-- name    : Spinor.hyperbolicCliffordAction_isSimpleModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:29.684492+00:00
-- url     : https://prove2.me/theorems/52edc162-2512-569e-abaf-bbc1baed8896
-- title:
--   Spinor: hyperbolic Clifford Action is Simple Module
-- statement:
--   The transported chosen-model Clifford module attached to an explicit hyperbolic presentation is
--   simple.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L312-L332
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L312-L332

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}

theorem Spinor.hyperbolicCliffordAction_isSimpleModule [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    letI := hyperbolicModule (K := K) (W := W) e
    IsSimpleModule (CliffordAlgebra Q) (IsotropicExteriorModel (K := K) W) := by sorry
