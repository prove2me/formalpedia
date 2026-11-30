-- Prove2me | Theorems.hex_71.hex_0b.Thm_TypeDensity_projective_cells_partition
-- name    : TypeDensity.projective_cells_partition
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:53:04.441199+00:00
-- url     : https://prove2.me/theorems/710b8172-3b06-47b1-af40-2fc633f20f7b
-- title:
--   **Projective cell partition.** The primitive coefficient vectors of length `n + 1` are partitioned into the projective cells of the divisors of degree `n`, each measurable with an explicit mass, and t
-- statement:
--   **Projective cell partition.** The primitive coefficient vectors of length `n + 1` are partitioned into the projective cells of the divisors of degree `n`, each measurable with an explicit mass, and the coefficient measure decomposes as a sum over cells.
-- source:
--   TypeDensity/Assembly/MonicCells.lean#L476-L549

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_a3.hex_f0.Def_TypeDensity_Blowup_Directions
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_2e.hex_89.Def_TypeDensity_Surfaces_Lengths
import Definitions.hex_99.hex_37.Def_TypeDensity_Surfaces_PowerSeries
import Definitions.hex_7d.hex_86.Def_TypeDensity_Formula_FiniteFieldCounts
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_5f.hex_81.Def_TypeDensity_Formula_PatternCounts
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_a1.hex_80.Def_TypeDensity_Blowup_Charts
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Definitions.hex_e3.hex_d6.Def_TypeDensity_Surfaces_TruncatedSeries
import Definitions.hex_bf.hex_cd.Def_TypeDensity_Blowup_TwoChartCurveData
import Definitions.hex_f1.hex_8e.Def_TypeDensity_Surfaces_ConcreteAtlas
import Definitions.hex_aa.hex_70.Def_TypeDensity_Recursion_Members
import Definitions.hex_00.hex_f2.Def_TypeDensity_Measure_MemberCharts
import Definitions.hex_f9.hex_e7.Def_TypeDensity_Recursion_Termination
import Definitions.hex_bb.hex_a6.Def_TypeDensity_Recursion_OrderDefect
import Definitions.hex_55.hex_6a.Def_TypeDensity_Assembly_NullBridges
import Definitions.hex_53.hex_76.Def_TypeDensity_Assembly_TypeEvents
import Definitions.hex_cd.hex_b5.Def_TypeDensity_Assembly_MonicCells
import Theorems.hex_5f.hex_39.Thm_TypeDensity_measure_inter_eq_sum_cells
import Theorems.hex_9e.hex_60.Thm_TypeDensity_projective_divisor_count
import Theorems.hex_ab.hex_37.Thm_TypeDensity_formPoly_coeff
import Theorems.hex_23.hex_72.Thm_TypeDensity_divisor_array_exists_unique
import Theorems.hex_e0.hex_23.Thm_TypeDensity_divisor_vector_properties
import Theorems.hex_fe.hex_c2.Thm_TypeDensity_formPoly_natDegree_le
import Theorems.hex_2f.hex_5e.Thm_TypeDensity_monic_polynomial_divisor
import Theorems.hex_0e.hex_fc.Thm_TypeDensity_cellMeasure_apply_of_measurableSet
import Theorems.hex_5c.hex_a7.Thm_TypeDensity_coefficient_measure_probability
import Theorems.hex_b0.hex_73.Thm_TypeDensity_projective_cell_mass
import Theorems.hex_ab.hex_89.Thm_TypeDensity_primitive_iff_residue_ne_zero
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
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
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.projective_cells_partition (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (htop : IsAdic (IsLocalRing.maximalIdeal O)) (n : ℕ) :
    (∃ S : Finset (ExceptionalDivisor (IsLocalRing.ResidueField O)), ∀ D, D ∈ S ↔ exceptionalDegree
      (IsLocalRing.ResidueField O) D = n) ∧ (∀ a : Fin (n+1) → O, primitive O a → ∃! D :
      ExceptionalDivisor (IsLocalRing.ResidueField O), exceptionalDegree
      (IsLocalRing.ResidueField O) D = n ∧ a ∈ projectiveCell O n
      (divisorVector (IsLocalRing.ResidueField O) n D)) ∧
      (∀ D : ExceptionalDivisor (IsLocalRing.ResidueField O), exceptionalDegree
      (IsLocalRing.ResidueField O) D = n → MeasurableSet
      (projectiveCell O n (divisorVector (IsLocalRing.ResidueField O) n D)) ∧ coefficientMeasure O
      (n+1) (projectiveCell O n (divisorVector (IsLocalRing.ResidueField O) n D)) =
      ((Nat.card (IsLocalRing.ResidueField O) : ℝ≥0∞) - 1) *
      (Nat.card (IsLocalRing.ResidueField O) : ℝ≥0∞)⁻¹ ^ (n+1) ∧ ∀ E : Set (Fin (n+1) → O),
      coefficientMeasure O (n+1) (E ∩ projectiveCell O n
      (divisorVector (IsLocalRing.ResidueField O) n D)) = coefficientMeasure O (n+1)
      (projectiveCell O n (divisorVector (IsLocalRing.ResidueField O) n D)) * cellMeasure O (n+1)
      (projectiveCell O n (divisorVector (IsLocalRing.ResidueField O) n D)) E) ∧ ∀ S : Finset
      (ExceptionalDivisor (IsLocalRing.ResidueField O)),
      (∀ D, D ∈ S ↔ exceptionalDegree (IsLocalRing.ResidueField O) D = n) → ∀ E : Set
      (Fin (n+1) → O), MeasurableSet E → coefficientMeasure O (n+1)
      (E ∩ {a : Fin (n+1) → O | primitive O a}) = ∑ D ∈ S, coefficientMeasure O (n+1)
      (E ∩ projectiveCell O n (divisorVector (IsLocalRing.ResidueField O) n D)) := by sorry
