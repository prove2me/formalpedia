-- Prove2me | Theorems.hex_c4.hex_57.Thm_Spinor_complementaryLineScalings_eq_transvection_four
-- name    : Spinor.complementaryLineScalings_eq_transvection_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:00:56.976861+00:00
-- url     : https://prove2.me/theorems/c4572be8-5e2c-5240-96bc-5667dba8eb1a
-- title:
--   Spinor: complementary Line Scalings eq transvection four
-- statement:
--   Two complementary line scalings with inverse parameters factor as four linear transvections.
--   This is the basis-free two-line diagonal block identity used later in determinant-one Levi
--   factorizations.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2359-L2544
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2359-L2544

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
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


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
omit [Invertible (2 : K)]

theorem Spinor.complementaryLineScalings_eq_transvection_four
    (f g : Module.Dual K W) (w u : W)
    (hf : f w = 1) (hg : g u = 1) (hfu : f u = 0) (hgw : g w = 0)
    (a : Kˣ) :
    lineScalingLinearEquiv (f := f) (w := w) hf a *
        lineScalingLinearEquiv (f := g) (w := u) hg a⁻¹ =
      LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)) • w))
        (by simp [hgw]) *
      LinearEquiv.transvection (f := -f) (v := ((-1 : K) • u))
        (by simp [hfu]) *
      LinearEquiv.transvection (f := -g) (v := (((1 : K) - (a : K)⁻¹) • w))
        (by simp [hgw]) *
      LinearEquiv.transvection (f := -f) (v := ((a : K) • u))
        (by simp [hfu]) := by sorry
