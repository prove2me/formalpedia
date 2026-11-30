-- Prove2me | Theorems.hex_80.hex_39.Thm_Spinor_finrank_evenExterior
-- name    : Spinor.finrank_evenExterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:34.826364+00:00
-- url     : https://prove2.me/theorems/803953b4-eb2e-5e4f-a80e-a6b6e3e2c9c1
-- title:
--   Spinor: finrank even Exterior
-- statement:
--   For positive Witt index, the chosen even half of `⋀W` has dimension `2^(dim W - 1)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2636-L2664
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2636-L2664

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

theorem Spinor.finrank_evenExterior (W : Submodule K V) (hW : 0 < Module.finrank K W) :
    Module.finrank K (evenExteriorSubmodule (K := K) W) = 2 ^ (Module.finrank K W - 1) := by sorry
