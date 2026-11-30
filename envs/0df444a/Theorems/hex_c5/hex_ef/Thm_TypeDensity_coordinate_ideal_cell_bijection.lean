-- Prove2me | Theorems.hex_c5.hex_ef.Thm_TypeDensity_coordinate_ideal_cell_bijection
-- name    : TypeDensity.coordinate_ideal_cell_bijection
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:44:25.620984+00:00
-- url     : https://prove2.me/theorems/c5eff90c-70c0-48bd-abfb-52f0d8cb9fcf
-- title:
--   The coordinate-ideal map of a division chart is a bijection onto the residue-ideal cell of `f`.
-- statement:
--   The coordinate-ideal map of a division chart is a bijection onto the residue-ideal cell of `f`.
-- source:
--   TypeDensity/Measure/Atlas.lean#L123-L139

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
import Theorems.hex_4d.hex_19.Thm_TypeDensity_principal_ideal_unit_invariance
import Theorems.hex_73.hex_75.Thm_TypeDensity_coordinateLift_smul_eq_mul
import Theorems.hex_ff.hex_0f.Thm_TypeDensity_coordinate_ideal_in_residue_cell
import Theorems.hex_a3.hex_0c.Thm_TypeDensity_normalizing_factor_is_unit
import Theorems.hex_36.hex_35.Thm_TypeDensity_normalizer_generator_equation
import Theorems.hex_1f.hex_19.Thm_TypeDensity_coordinate_ideal_injective
import Theorems.hex_37.hex_da.Thm_TypeDensity_residue_ideal_has_fixed_generator_lift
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
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.coordinate_ideal_cell_bijection (O R : Type) [CommRing O] [CommRing R] [Algebra O R] (n : ℕ)
    (pi : O) (b : Fin n → R) (E : R ≃ₗ[O] ((Fin n → O) × R))
    [IsAdicComplete (Ideal.span {pi}) ((Fin n → O) × R)] [IsDomain R] [IsLocalRing R]
    (hp0 : algebraMap O R pi ≠ 0) (hpm : algebraMap O R pi ∈ IsLocalRing.maximalIdeal R) (f : R)
    (hE : ∀ s, E.symm s = divisionMap f b s)
    (hf : Function.Injective
      (fun x : R ⧸ Ideal.span {algebraMap O R pi} => x *
      Ideal.Quotient.mk (Ideal.span {algebraMap O R pi}) f))
    :
    Function.Injective (coordinateIdeal pi f b) ∧ Set.range (coordinateIdeal pi f b) =
      residueIdealCell (algebraMap O R pi) f := by sorry
