-- Prove2me | Theorems.hex_80.hex_5c.Thm_TypeDensity_congruence_bijection_measure_preserving
-- name    : TypeDensity.congruence_bijection_measure_preserving
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:19:42.676789+00:00
-- url     : https://prove2.me/theorems/805c1d9b-de98-4880-90ac-f9dd82bde8e8
-- title:
--   A surjection preserving every adic congruence preserves any probability measure on adic cylinders that gives all balls of the same radius the same mass.
-- statement:
--   A surjection preserving every adic congruence preserves any probability measure on adic cylinders that gives all balls of the same radius the same mass.
-- source:
--   TypeDensity/Measure/StateVolumes.lean#L105-L127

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
import Definitions.hex_e3.hex_d6.Def_TypeDensity_Surfaces_TruncatedSeries
import Theorems.hex_7b.hex_35.Thm_TypeDensity_congruence_bijection_measurable
import Theorems.hex_2e.hex_45.Thm_TypeDensity_finite_measures_from_cylinders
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
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.congruence_bijection_measure_preserving (O V : Type) [CommRing O] [AddCommGroup V]
    [Module O V] (I : Ideal O) [MeasurableSpace V]
    (hgen : ‹MeasurableSpace V› = adicCylinderSpace I V) (F : V → V) (honto : Function.Surjective F)
    (hcong : ∀ j x y, adicCongr I j (F x) (F y) ↔ adicCongr I j x y) (mu : MeasureTheory.Measure V)
    [MeasureTheory.IsProbabilityMeasure mu]
    (hball : ∀ j (x y : V), mu {z | adicCongr I j z x} = mu {z | adicCongr I j z y}) :
    MeasureTheory.MeasurePreserving F mu mu := by sorry
