-- Prove2me | Theorems.hex_5c.hex_bb.Thm_TypeDensity_actual_negative_twist_kernel_zero
-- name    : TypeDensity.actual_negative_twist_kernel_zero
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:44:52.219704+00:00
-- url     : https://prove2.me/theorems/5cbb51b3-776a-4cba-8d24-dbb8bea6195b
-- title:
--   In negative twist (`n ≤ d`), the finite Čech differential of the two-chart cover, truncated at level `n`, is injective.
-- statement:
--   In negative twist (`n ≤ d`), the finite Čech differential of the two-chart cover, truncated at level `n`, is injective.
-- source:
--   TypeDensity/Blowup/NilpotentGluing.lean#L304-L330

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
import Definitions.hex_7d.hex_86.Def_TypeDensity_Formula_FiniteFieldCounts
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_a1.hex_80.Def_TypeDensity_Blowup_Charts
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Theorems.hex_9b.hex_e4.Thm_TypeDensity_blowup_chart_relation
import Theorems.hex_88.hex_34.Thm_TypeDensity_chart_layer_polynomial_coordinates
import Theorems.hex_ba.hex_27.Thm_TypeDensity_overlap_layer_laurent_coordinates
import Theorems.hex_cd.hex_d7.Thm_TypeDensity_principalLayerMap_apply_eq_mk
import Theorems.hex_70.hex_94.Thm_TypeDensity_invSelf_pow_eq_selfZPow
import Theorems.hex_33.hex_c7.Thm_TypeDensity_beta_right_chartBase
import Theorems.hex_64.hex_7a.Thm_TypeDensity_mk_mem_principalLayer
import Theorems.hex_8e.hex_54.Thm_TypeDensity_negative_laurent_twist_has_no_kernel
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
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PicardGroup
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.Group.NatPowAssoc
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.actual_negative_twist_kernel_zero (R : Type) [CommRing R] (t x : R)
    (hreg : RegularParameterPair R t x) (beta : BlowupRestriction R t x)
    (hregSwap : RegularParameterPair R x t) (d n : ℕ) (hn : n ≤ d)
    (h : cechInputLattice R t x n ≤ (cechOutputLattice R t x n).comap
      (fullCechDifferential R t x beta d)) :
    Function.Injective (finiteCechDifferential R t x beta d n h) := by sorry
