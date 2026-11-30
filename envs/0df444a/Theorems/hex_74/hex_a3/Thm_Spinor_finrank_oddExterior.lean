-- Prove2me | Theorems.hex_74.hex_a3.Thm_Spinor_finrank_oddExterior
-- name    : Spinor.finrank_oddExterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:19.116694+00:00
-- url     : https://prove2.me/theorems/74a34a5d-caf8-5dd6-8dce-81cbbf1a01a9
-- title:
--   Spinor: finrank odd Exterior
-- statement:
--   For positive Witt index, the chosen odd half of `⋀W` has dimension `2^(dim W - 1)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2667-L2670
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2667-L2670

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W : Submodule K V}

theorem Spinor.finrank_oddExterior (W : Submodule K V) (hW : 0 < Module.finrank K W) :
    Module.finrank K (oddExteriorSubmodule (K := K) W) = 2 ^ (Module.finrank K W - 1) := by sorry
