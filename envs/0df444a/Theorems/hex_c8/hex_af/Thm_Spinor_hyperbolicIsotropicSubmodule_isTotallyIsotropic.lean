-- Prove2me | Theorems.hex_c8.hex_af.Thm_Spinor_hyperbolicIsotropicSubmodule_isTotallyIsotropic
-- name    : Spinor.hyperbolicIsotropicSubmodule_isTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:11.995013+00:00
-- url     : https://prove2.me/theorems/c8af4c43-5cbc-5b74-9b65-c63bee673fa2
-- title:
--   Spinor: hyperbolic Isotropic Submodule is Totally Isotropic
-- statement:
--   The isotropic subspace carried by an explicit hyperbolic presentation is totally isotropic.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2698-L2702
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2698-L2702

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

theorem Spinor.hyperbolicIsotropicSubmodule_isTotallyIsotropic {Q : QuadraticForm K V} {W : Submodule K V}
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Q.IsTotallyIsotropic (hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := W) e) := by sorry
