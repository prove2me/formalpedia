-- Prove2me | Theorems.hex_95.hex_b3.Thm_Spinor_splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
-- name    : Spinor.splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:34.885792+00:00
-- url     : https://prove2.me/theorems/95b3b681-af59-53fb-9782-b60e62f38194
-- title:
--   Spinor: split Clifford Action mul eq smul exterior Map mul of eq smul exterior Map
-- statement:
--   Multiplying two Clifford operators whose split actions are scalar multiples of exterior maps
--   multiplies both the scalars and the underlying linear equivalences.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1835-L1848
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1835-L1848

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]

theorem Spinor.splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
    {W : Submodule K V} [FiniteDimensional K W]
    {x y : CliffordAlgebra (QuadraticForm.dualProd K W)} {c d : K}
    {e f : W ≃ₗ[K] W}
    (hx : splitCliffordAction (K := K) W x =
      c • (ExteriorAlgebra.map ((e : W →ₗ[K] W))).toLinearMap)
    (hy : splitCliffordAction (K := K) W y =
      d • (ExteriorAlgebra.map ((f : W →ₗ[K] W))).toLinearMap) :
    splitCliffordAction (K := K) W (x * y) =
      (c * d) •
        (ExteriorAlgebra.map (((e * f : W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by sorry
