-- Prove2me | Theorems.hex_b5.hex_98.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_range_dualProdLine_eq_squareScalingSubgroup
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_range_dualProdLine_eq_squareScalingSubgroup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:24.215581+00:00
-- url     : https://prove2.me/theorems/b598cb3b-947c-5a64-8cba-5c3ff66e056b
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional range dual Prod Line eq square Scaling Subgroup
-- statement:
--   The split-line ambient spin image is exactly the square-scaling subgroup.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OddClassification.lean#L827-L1011
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OddClassification.lean#L827-L1011

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
set_option autoImplicit false
open Spinor
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M]
open CliffordAlgebra
variable [Invertible (2 : K)]

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_range_dualProdLine_eq_squareScalingSubgroup :
    MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K K)) =
      dualProdLineSquareScalingSubgroup (K := K) := by sorry
