-- Prove2me | Theorems.hex_9e.hex_b6.Thm_Spinor_finrank_oddWittExterior_of_hyperbolic
-- name    : Spinor.finrank_oddWittExterior_of_hyperbolic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:32.228005+00:00
-- url     : https://prove2.me/theorems/9eb682c1-291c-56ce-92fd-88fdaa5964e1
-- title:
--   Spinor: finrank odd Witt Exterior of hyperbolic
-- statement:
--   In the split hyperbolic case, the odd half-spin space has dimension `2^(dim(V)/2 - 1)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2928-L2936
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2928-L2936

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

theorem Spinor.finrank_oddWittExterior_of_hyperbolic (Q : QuadraticForm K V)
    (hQ : 0 < Q.wittIndex)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module.finrank K (oddWittExterior (K := K) Q) = 2 ^ (Module.finrank K V / 2 - 1) := by sorry
