-- Prove2me | Theorems.hex_8c.hex_23.Thm_Spinor_wittIndex_eq_finrank_of_hyperbolic
-- name    : Spinor.wittIndex_eq_finrank_of_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:20.789377+00:00
-- url     : https://prove2.me/theorems/8c234acc-7693-5df7-9612-2e40e8c024b6
-- title:
--   Spinor: witt Index eq finrank of hyperbolic
-- statement:
--   Any explicit hyperbolic presentation `Q ≃ dualProd K W` realizes the full Witt index.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2832-L2865
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2832-L2865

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
variable [Invertible (2 : K)]

theorem Spinor.wittIndex_eq_finrank_of_hyperbolic
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Q.wittIndex = Module.finrank K W := by sorry
