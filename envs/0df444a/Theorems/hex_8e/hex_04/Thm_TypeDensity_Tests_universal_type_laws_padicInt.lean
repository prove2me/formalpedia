-- Prove2me | Theorems.hex_8e.hex_04.Thm_TypeDensity_Tests_universal_type_laws_padicInt
-- name    : TypeDensity.Tests.universal_type_laws_padicInt
-- status  : Proved
-- author  : @asving
-- created : 2026-11-11T20:01:32.4872+00:00
-- url     : https://prove2.me/theorems/8e04565e-a11b-44d8-a531-4f4c1f186882
-- title:
--   Theorem 1.1 over `ℤ_[p]` in terms of rational functions: the values at `p` of the three universal rational functions are nonnegative and are the monic, cluster and projective probabilities.
-- statement:
--   **Theorem 1.1 over `ℤ_[p]`, in terms of rational functions.** The values at `p` of the rational functions of `monicExpr n σ`, `clusterExpr n σ`, `projectiveExpr n σ` are nonnegative, and they are the monic, cluster and projective probabilities of type `σ` over `ℤ_[p]`.
-- source:
--   Tests/PadicInt.lean#L92-L107

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_51.hex_79.Def_TypeDensity_Cluster_Defs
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
import Definitions.hex_81.hex_a9.Def_TypeDensity_Blowup_DivisorPoints
import Definitions.hex_4b.hex_0e.Def_TypeDensity_Measure_MemberBoxes
import Definitions.hex_5a.hex_8d.Def_TypeDensity_Recursion_ChildMembers
import Definitions.hex_25.hex_58.Def_TypeDensity_Recursion_RootCellLaw
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Definitions.hex_b0.hex_80.Def_TypeDensity_Tests_NonVacuity
import Definitions.hex_6f.hex_a1.Def_TypeDensity_Tests_Regression
import Definitions.hex_93.hex_a3.Def_TypeDensity_Tests_PadicInt
import Theorems.hex_0e.hex_86.Thm_TypeDensity_Tests_isAdic_maximalIdeal_padicInt
import Theorems.hex_1e.hex_64.Thm_TypeDensity_Tests_card_residueField_padicInt
import Theorems.hex_b0.hex_4e.Thm_TypeDensity_universal_type_laws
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
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Separation.Lemmas
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.Basic
set_option autoImplicit false

open TypeDensity TypeDensity.Tests
open IsLocalRing Topology
variable (p : ℕ) [hp : Fact p.Prime]
attribute [local instance] TypeDensity.Tests.padicIntMeasurableSpace TypeDensity.Tests.padicIntBorelSpace

theorem TypeDensity.Tests.universal_type_laws_padicInt (n : ℕ) (σ : FactorType) :
    (0 ≤ RatFunc.eval (RingHom.id ℚ) (p : ℚ) (monicExpr n σ).rational ∧
      monicDensity ℤ_[p] n σ = ENNReal.ofReal
        ((RatFunc.eval (RingHom.id ℚ) (p : ℚ) (monicExpr n σ).rational : ℚ) : ℝ)) ∧
    (0 ≤ RatFunc.eval (RingHom.id ℚ) (p : ℚ) (clusterExpr n σ).rational ∧
      clusterDensity ℤ_[p] n σ = ENNReal.ofReal
        ((RatFunc.eval (RingHom.id ℚ) (p : ℚ) (clusterExpr n σ).rational : ℚ) : ℝ)) ∧
    (0 ≤ RatFunc.eval (RingHom.id ℚ) (p : ℚ) (projectiveExpr n σ).rational ∧
      projectiveDensity ℤ_[p] n σ = ENNReal.ofReal
        ((RatFunc.eval (RingHom.id ℚ) (p : ℚ) (projectiveExpr n σ).rational : ℚ) : ℝ)) := by sorry
