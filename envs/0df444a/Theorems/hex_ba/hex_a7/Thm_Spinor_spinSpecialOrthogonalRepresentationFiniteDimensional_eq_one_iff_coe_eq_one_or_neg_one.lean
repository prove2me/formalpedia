-- Prove2me | Theorems.hex_ba.hex_a7.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_eq_one_iff_coe_eq_one_or_neg_one
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_eq_one_iff_coe_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:54.278981+00:00
-- url     : https://prove2.me/theorems/baa7950a-985b-53b2-9ac4-47c7bf956f22
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional eq one iff coe eq one or neg one
-- statement:
--   The factored ambient spin map into `SO(V,Q)` has the same finite-dimensional kernel
--   description as the ambient isometry map.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L168-L182
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L168-L182

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_eq_one_iff_coe_eq_one_or_neg_one
    [FiniteDimensional K V] (hQ : Q.Nondegenerate) (x : spinGroup Q) :
    spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Q) x = 1 ↔
      (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by sorry
