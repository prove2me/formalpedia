-- Prove2me | Theorems.hex_d5.hex_d2.Thm_Spinor_dualProd_nondegenerate
-- name    : Spinor.dualProd_nondegenerate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:22.32877+00:00
-- url     : https://prove2.me/theorems/d5d2733e-706d-5aa5-b78f-5fbb1b20322f
-- title:
--   Spinor: dual Prod nondegenerate
-- statement:
--   The split hyperbolic form on `W* × W` is nondegenerate.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2747-L2769
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2747-L2769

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
variable [Invertible (2 : K)]

theorem Spinor.dualProd_nondegenerate (W : Submodule K V) :
    (QuadraticForm.dualProd K W).Nondegenerate := by sorry
