-- Prove2me | Theorems.hex_59.hex_e5.Thm_Spinor_finrank_evenExterior_eq_finrank_oddExterior
-- name    : Spinor.finrank_evenExterior_eq_finrank_oddExterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:49.653568+00:00
-- url     : https://prove2.me/theorems/59e54561-0a67-5db4-b29d-5b6ec47d6b3e
-- title:
--   Spinor: finrank even Exterior eq finrank odd Exterior
-- statement:
--   For positive Witt index, the chosen even and odd halves of `⋀W` have the same dimension.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2629-L2633
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2629-L2633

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

theorem Spinor.finrank_evenExterior_eq_finrank_oddExterior (W : Submodule K V)
    (hW : 0 < Module.finrank K W) :
    Module.finrank K (evenExteriorSubmodule (K := K) W) =
      Module.finrank K (oddExteriorSubmodule (K := K) W) := by sorry
