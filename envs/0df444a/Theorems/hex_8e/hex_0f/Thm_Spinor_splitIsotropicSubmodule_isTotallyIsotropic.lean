-- Prove2me | Theorems.hex_8e.hex_0f.Thm_Spinor_splitIsotropicSubmodule_isTotallyIsotropic
-- name    : Spinor.splitIsotropicSubmodule_isTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:35.000875+00:00
-- url     : https://prove2.me/theorems/8e0fe0d3-7727-57c4-ab77-16717db00253
-- title:
--   Spinor: split Isotropic Submodule is Totally Isotropic
-- statement:
--   The standard split factor `0 × W` is totally isotropic in `W* × W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2685-L2690
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2685-L2690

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

theorem Spinor.splitIsotropicSubmodule_isTotallyIsotropic (W : Submodule K V) :
    (QuadraticForm.dualProd K W).IsTotallyIsotropic (splitIsotropicSubmodule (K := K) (V := V) W) := by sorry
