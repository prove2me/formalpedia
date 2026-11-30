-- Prove2me | Theorems.hex_c2.hex_f2.Thm_Spinor_finrank_evenWittExterior_of_hyperbolic
-- name    : Spinor.finrank_evenWittExterior_of_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:29.639492+00:00
-- url     : https://prove2.me/theorems/c2f29664-7de0-5a37-9a64-bd240201d2e6
-- title:
--   Spinor: finrank even Witt Exterior of hyperbolic
-- statement:
--   In the split hyperbolic case, the even half-spin space has dimension `2^(dim(V)/2 - 1)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2917-L2925
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2917-L2925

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

theorem Spinor.finrank_evenWittExterior_of_hyperbolic (Q : QuadraticForm K V)
    (hQ : 0 < Q.wittIndex)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module.finrank K (evenWittExterior (K := K) Q) = 2 ^ (Module.finrank K V / 2 - 1) := by sorry
