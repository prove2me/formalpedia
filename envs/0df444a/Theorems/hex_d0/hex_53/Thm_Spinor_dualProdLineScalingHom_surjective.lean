-- Prove2me | Theorems.hex_d0.hex_53.Thm_Spinor_dualProdLineScalingHom_surjective
-- name    : Spinor.dualProdLineScalingHom_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:42.30201+00:00
-- url     : https://prove2.me/theorems/d053583c-f931-5d6a-aa30-aed16d7491e7
-- title:
--   Spinor: dual Prod Line Scaling Hom surjective
-- statement:
--   The split-line scaling family exhausts `SO(1,1)`: every determinant-one isometry preserves the
--   two isotropic lines and is uniquely determined by its scalar on the primal line.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3987-L4197
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3987-L4197

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K] [Invertible (2 : K)]

theorem Spinor.dualProdLineScalingHom_surjective :
    Function.Surjective (dualProdLineScalingHom (K := K)) := by sorry
