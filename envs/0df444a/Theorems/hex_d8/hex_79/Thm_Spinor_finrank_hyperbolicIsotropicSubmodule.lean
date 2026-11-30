-- Prove2me | Theorems.hex_d8.hex_79.Thm_Spinor_finrank_hyperbolicIsotropicSubmodule
-- name    : Spinor.finrank_hyperbolicIsotropicSubmodule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:14.129201+00:00
-- url     : https://prove2.me/theorems/d87963cc-01ea-5a55-a3ba-dbf1f1f82e74
-- title:
--   Spinor: finrank hyperbolic Isotropic Submodule
-- statement:
--   The isotropic subspace carried by an explicit hyperbolic presentation has the expected rank.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2705-L2717
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2705-L2717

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

theorem Spinor.finrank_hyperbolicIsotropicSubmodule {Q : QuadraticForm K V} {W : Submodule K V}
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module.finrank K (hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := W) e) =
      Module.finrank K W := by sorry
