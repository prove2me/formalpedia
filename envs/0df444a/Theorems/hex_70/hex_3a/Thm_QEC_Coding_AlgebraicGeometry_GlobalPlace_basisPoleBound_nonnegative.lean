-- Prove2me | Theorems.hex_70.hex_3a.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_basisPoleBound_nonnegative
-- name    : QEC.Coding.AlgebraicGeometry.GlobalPlace.basisPoleBound_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T18:57:09.143197+00:00
-- url     : https://prove2.me/theorems/703af7ba-8873-4bb5-aa20-55fafcb00c7c
-- title:
--   Global Place: basis Pole Bound nonnegative
-- statement:
--   The common pole bound of a finite family is effective.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/RiemannRoch/PolarFamily.lean#L148-L155
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/RiemannRoch/PolarFamily.lean#L148-L155

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Definitions.hex_43.hex_7e.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_EffectiveDimensionBound
import Definitions.hex_5f.hex_0e.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_PolarFamily
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open Polynomial Submodule
open scoped BigOperators Polynomial RatFunc WithZero
noncomputable section
variable (k F : Type*) [Field k] [Finite k] [Field F]
variable [π : Algebra (Polynomial k) F] [ρ : Algebra (RatFunc k) F]
variable [τ : IsScalarTower (Polynomial k) (RatFunc k) F]
variable [φ : _root_.FunctionField k F]
variable [s : Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.riemannRochPolarFamilyAlgebra
attribute [local instance] riemannRochPolarFamilyAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.riemannRochPolarFamilyPolynomialScalarTower
attribute [local instance] riemannRochPolarFamilyPolynomialScalarTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.riemannRochPolarFamilyRationalScalarTower
attribute [local instance] riemannRochPolarFamilyRationalScalarTower
open QEC.Coding.AlgebraicGeometry.GlobalPlace
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.riemannRochPolarFamilyFiniteDimensional
attribute [local instance] riemannRochPolarFamilyFiniteDimensional

theorem QEC.Coding.AlgebraicGeometry.GlobalPlace.basisPoleBound_nonnegative {ι : Type*} [Fintype ι] (b : ι → F) :
    Divisor.Nonnegative (basisPoleBound (k := k) (F := F) b) := by sorry
