-- Prove2me | Theorems.hex_c0.hex_2d.Thm_Spinor_topExteriorPairing_splitGeneratorAction_left
-- name    : Spinor.topExteriorPairing_splitGeneratorAction_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:01.814815+00:00
-- url     : https://prove2.me/theorems/c02db1e1-2412-5246-8f6b-3928f1bdaafd
-- title:
--   Spinor: top Exterior Pairing split Generator Action left
-- statement:
--   The Spinor construction uses the top Exterior Pairing split Generator Action left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1037-L1047
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1037-L1047

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]

theorem Spinor.topExteriorPairing_splitGeneratorAction_left (W : Submodule K V)
    [FiniteDimensional K W] (z : Module.Dual K W × W)
    (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (splitGeneratorAction (K := K) W z x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (splitGeneratorAction (K := K) W z y) := by sorry
