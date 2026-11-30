-- Prove2me | Theorems.hex_72.hex_1a.Thm_Spinor_eq_smul_exteriorMap_of_map_one_and_wedgeAction
-- name    : Spinor.eq_smul_exteriorMap_of_map_one_and_wedgeAction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:50.48584+00:00
-- url     : https://prove2.me/theorems/721a6880-cf9c-54d5-a3c8-ee78595f32e2
-- title:
--   Spinor: eq smul exterior Map of map one and wedge Action
-- statement:
--   The Spinor construction uses the eq smul exterior Map of map one and wedge Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1236-L1277
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1236-L1277

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {I : Type*} [LinearOrder I]
omit [Invertible (2 : K)]

theorem Spinor.eq_smul_exteriorMap_of_map_one_and_wedgeAction
    {W : Submodule K V} (b : Module.Basis I K W) (g : W →ₗ[K] W)
    (φ : IsotropicExteriorModel (K := K) W →ₗ[K] IsotropicExteriorModel (K := K) W)
    (c : K)
    (h1 : φ 1 = algebraMap K _ c)
    (hι : ∀ w x, φ (wedgeAction (K := K) W w x) =
        wedgeAction (K := K) W (g w) (φ x)) :
    φ = c • (ExteriorAlgebra.map g).toLinearMap := by sorry
