-- Prove2me | Theorems.hex_6c.hex_e4.Thm_TypeDensity_padicIntegers_residueField_finite
-- name    : TypeDensity.padicIntegers_residueField_finite
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:01:49.530492+00:00
-- url     : https://prove2.me/theorems/6ce41088-4146-4f3d-ad25-3bce29f1fdb8
-- title:
--   The ring of integers of a finite extension of `ℚ_[p]` has finite residue field.
-- statement:
--   The ring of integers of a finite extension of `ℚ_[p]` has finite residue field.
-- source:
--   TypeDensity/Measure/PrimitiveLocus.lean#L350-L367

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Theorems.hex_f3.hex_37.Thm_TypeDensity_integral_local_extension_unique_prime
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
open MeasureTheory
open scoped BigOperators ENNReal

theorem TypeDensity.padicIntegers_residueField_finite (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hdvr : IsDiscreteValuationRing (padicIntegers p K)) :
    letI := hdvr; Finite (IsLocalRing.ResidueField (padicIntegers p K)) := by sorry
