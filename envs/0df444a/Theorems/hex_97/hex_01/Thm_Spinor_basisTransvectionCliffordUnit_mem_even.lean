-- Prove2me | Theorems.hex_97.hex_01.Thm_Spinor_basisTransvectionCliffordUnit_mem_even
-- name    : Spinor.basisTransvectionCliffordUnit_mem_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:04:26.537971+00:00
-- url     : https://prove2.me/theorems/97017d64-882a-5465-810d-1ae947a00624
-- title:
--   Spinor: basis Transvection Clifford Unit mem even
-- statement:
--   The Spinor construction uses the basis Transvection Clifford Unit mem even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2669-L2676
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2669-L2676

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

theorem Spinor.basisTransvectionCliffordUnit_mem_even
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    (((basisTransvectionCliffordUnit (K := K) (W := W) b t :
        (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
      CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        CliffordAlgebra.even (QuadraticForm.dualProd K W) := by sorry
