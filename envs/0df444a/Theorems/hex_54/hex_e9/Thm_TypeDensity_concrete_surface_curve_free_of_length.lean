-- Prove2me | Theorems.hex_54.hex_e9.Thm_TypeDensity_concrete_surface_curve_free_of_length
-- name    : TypeDensity.concrete_surface_curve_free_of_length
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:25:32.186642+00:00
-- url     : https://prove2.me/theorems/54e9ac22-682b-462f-a5f8-5b49ad7c4a65
-- title:
--   For `f` regular modulo `π`, the curve ring `R/(f)` is free over `O` of rank equal to the length of `R/(π, f)`.
-- statement:
--   For `f` regular modulo `π`, the curve ring `R/(f)` is free over `O` of rank equal to the length of `R/(π, f)`.
-- source:
--   TypeDensity/Surfaces/Regularity.lean#L520-L578

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_a1.hex_80.Def_TypeDensity_Blowup_Charts
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Theorems.hex_c5.hex_b5.Thm_TypeDensity_residue_basis_family_lift_along_reduction
import Theorems.hex_6e.hex_34.Thm_TypeDensity_residue_basis_family_of_length
import Theorems.hex_40.hex_05.Thm_TypeDensity_concrete_surface_residueField_equiv
import Theorems.hex_83.hex_d0.Thm_TypeDensity_concrete_surface_isLocalRing
import Theorems.hex_8b.hex_f5.Thm_TypeDensity_concrete_surface_curve_basis
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PicardGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.concrete_surface_curve_free_of_length (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (pi : O)
    (hpi : Irreducible pi) (u : (TwoSeries O)ˣ) (a b : ℕ) (ha : 0 < a)
    (f : ConcreteSurface O pi u a b)
    (hf : Function.Injective
      (fun w : ConcreteSurface O pi u a b ⧸ Ideal.span
      {algebraMap O (ConcreteSurface O pi u a b) pi} => Ideal.Quotient.mk
      (Ideal.span {algebraMap O (ConcreteSurface O pi u a b) pi}) f * w)) (N : ℕ)
    (hN : Module.length (ConcreteSurface O pi u a b)
      (ConcreteSurface O pi u a b ⧸ Ideal.span {algebraMap O (ConcreteSurface O pi u a b) pi, f}) =
      N) :
    Module.Free O (ConcreteSurface O pi u a b ⧸ Ideal.span {f}) ∧ Module.Finite O
      (ConcreteSurface O pi u a b ⧸ Ideal.span {f}) ∧ Module.finrank O
      (ConcreteSurface O pi u a b ⧸ Ideal.span {f}) = N := by sorry
