-- Prove2me | Theorems.hex_58.hex_3b.Thm_Spinor_topExteriorPairing_wedgeAction_left
-- name    : Spinor.topExteriorPairing_wedgeAction_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:52.178261+00:00
-- url     : https://prove2.me/theorems/583b53f3-b6e4-520b-ae55-8533d755eac4
-- title:
--   Spinor: top Exterior Pairing wedge Action left
-- statement:
--   The Spinor construction uses the top Exterior Pairing wedge Action left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L271-L277
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L271-L277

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

theorem Spinor.topExteriorPairing_wedgeAction_left (W : Submodule K V)
    [FiniteDimensional K W] (w : W) (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (wedgeAction (K := K) W w x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (wedgeAction (K := K) W w y) := by sorry
