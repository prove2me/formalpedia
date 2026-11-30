-- Prove2me | Theorems.hex_86.hex_9a.Thm_TypeDensity_polynomial_type_iff_algebra_type
-- name    : TypeDensity.polynomial_type_iff_algebra_type
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:44:07.644448+00:00
-- url     : https://prove2.me/theorems/869ad725-0d0c-4489-b06d-223bdb21bcdb
-- title:
--   For monic `F ∈ O[X]`, the image of `F` in `K[X]` has polynomial type `σ` iff `O[X]/(F)` has algebra type `σ`.
-- statement:
--   For monic `F ∈ O[X]`, the image of `F` in `K[X]` has polynomial type `σ` iff `O[X]/(F)` has algebra type `σ`.
-- source:
--   TypeDensity/Algebra/FactorInvariant.lean#L273-L322

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Theorems.hex_66.hex_be.Thm_TypeDensity_adjoinRoot_base_change
import Theorems.hex_58.hex_0b.Thm_TypeDensity_squarefree_of_isReduced_adjoinRoot
import Theorems.hex_9e.hex_90.Thm_TypeDensity_squarefree_monic_has_polynomial_type
import Theorems.hex_98.hex_19.Thm_TypeDensity_integral_closure_algEquiv
import Theorems.hex_68.hex_b6.Thm_TypeDensity_pi_field_matching
import Theorems.hex_e1.hex_9e.Thm_TypeDensity_algebra_type_unique
import Theorems.hex_60.hex_02.Thm_TypeDensity_polynomial_quotient_product_equiv
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Henselian
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
set_option autoImplicit false

open TypeDensity
open Polynomial

theorem TypeDensity.polynomial_type_iff_algebra_type (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Finite (IsLocalRing.ResidueField O)] (F : Polynomial O) (hF : F.Monic) (σ : FactorType) :
    HasPolynomialTypeF O (F.map (algebraMap O (BaseField O))) σ ↔
      HasAlgebraType O (AdjoinRoot F) σ := by sorry
