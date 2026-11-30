-- Prove2me | Theorems.hex_49.hex_d5.Thm_Spinor_basisTransvectionCliffordUnit_mem_unitary
-- name    : Spinor.basisTransvectionCliffordUnit_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:04:26.426565+00:00
-- url     : https://prove2.me/theorems/49d5428a-dcb0-5750-b06f-6e521f91ab46
-- title:
--   Spinor: basis Transvection Clifford Unit mem unitary
-- statement:
--   The Spinor construction uses the basis Transvection Clifford Unit mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2659-L2666
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2659-L2666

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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]

theorem Spinor.basisTransvectionCliffordUnit_mem_unitary
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    (((basisTransvectionCliffordUnit (K := K) (W := W) b t :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) := by sorry
