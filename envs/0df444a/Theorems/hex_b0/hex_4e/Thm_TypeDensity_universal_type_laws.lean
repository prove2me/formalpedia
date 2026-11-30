-- Prove2me | Theorems.hex_b0.hex_4e.Thm_TypeDensity_universal_type_laws
-- name    : TypeDensity.universal_type_laws
-- status  : Proved
-- author  : @asving
-- created : 2026-11-11T18:53:51.89143+00:00
-- url     : https://prove2.me/theorems/b04ed4ee-9de3-43e3-8c6a-fbae1543ec0c
-- title:
--   Theorem 1.1 (universal type laws), packaged: rational functions `A, B, R ∈ ℚ(q)`, regular and nonnegative at prime powers, give the monic, cluster and projective probabilities over every complete DVR.
-- statement:
--   **Theorem 1.1 (universal type laws), packaged.** For every degree `n` and every type `σ` there are rational functions `A, B, R ∈ ℚ(q)` — namely the rational functions of `monicExpr n σ`, `clusterExpr n σ`, `projectiveExpr n σ` — such that
--
--   * `A`, `B`, `R` are regular at every prime power, and their values there are nonnegative;
--   * over every complete discrete valuation ring `O` with finite residue field `k` (any characteristic, any ramification; adic topology, Borel σ-algebra, normalized Haar measure), with `q = |k|`, the values `A(q)`, `B(q)`, `R(q)` are nonnegative rational numbers and the monic, cluster and projective probabilities of type `σ` are `A(q)`, `B(q)`, `R(q)`.
--
--   Each probability clause has the form `0 ≤ r ∧ density = ENNReal.ofReal r`. The two parts together determine the density exactly: `ENNReal.ofReal` is injective on nonnegative reals, so no clamping at `0` is possible, and the density is finite. The values are those of Mathlib's `RatFunc.eval`, so the convention `0⁻¹ = 0` of `Expr.eval` does not enter the statement.
-- source:
--   TypeDensity/Corollaries/RationalForm.lean#L100-L150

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
import Theorems.hex_12.hex_86.Thm_TypeDensity_main_dvr_cluster
import Theorems.hex_80.hex_6d.Thm_TypeDensity_cluster_formula_regular
import Theorems.hex_a1.hex_81.Thm_TypeDensity_monicExpr_eval_nonneg
import Theorems.hex_0a.hex_b7.Thm_TypeDensity_projectiveExpr_eval_nonneg
import Theorems.hex_30.hex_21.Thm_TypeDensity_clusterExpr_eval_nonneg
import Theorems.hex_49.hex_d9.Thm_TypeDensity_cluster_rational_eval
import Theorems.hex_1e.hex_a9.Thm_TypeDensity_finite_field_card_primePower
import Theorems.hex_6f.hex_3d.Thm_TypeDensity_global_rational_eval
import Theorems.hex_56.hex_54.Thm_TypeDensity_global_formula_regular
import Theorems.hex_75.hex_5f.Thm_TypeDensity_main_dvr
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
set_option autoImplicit false

open TypeDensity
open scoped ENNReal

theorem TypeDensity.universal_type_laws (n : ℕ) (σ : FactorType) :
    ∃ A B R : RatFunc ℚ,
      A = (monicExpr n σ).rational ∧ B = (clusterExpr n σ).rational ∧
      R = (projectiveExpr n σ).rational ∧
      (∀ q : ℕ, PrimePower q → RegularAt A q ∧ RegularAt B q ∧ RegularAt R q) ∧
      (∀ q : ℕ, PrimePower q →
        0 ≤ RatFunc.eval (RingHom.id ℚ) (q : ℚ) A ∧ 0 ≤ RatFunc.eval (RingHom.id ℚ) (q : ℚ) B ∧
        0 ≤ RatFunc.eval (RingHom.id ℚ) (q : ℚ) R) ∧
      ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
        [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
        [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
        [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O],
        IsAdic (IsLocalRing.maximalIdeal O) →
          (0 ≤ RatFunc.eval (RingHom.id ℚ) ((Nat.card (IsLocalRing.ResidueField O) : ℕ) : ℚ) A ∧
            monicDensity O n σ = ENNReal.ofReal ((RatFunc.eval (RingHom.id ℚ)
              ((Nat.card (IsLocalRing.ResidueField O) : ℕ) : ℚ) A : ℚ) : ℝ)) ∧
          (0 ≤ RatFunc.eval (RingHom.id ℚ) ((Nat.card (IsLocalRing.ResidueField O) : ℕ) : ℚ) B ∧
            clusterDensity O n σ = ENNReal.ofReal ((RatFunc.eval (RingHom.id ℚ)
              ((Nat.card (IsLocalRing.ResidueField O) : ℕ) : ℚ) B : ℚ) : ℝ)) ∧
          (0 ≤ RatFunc.eval (RingHom.id ℚ) ((Nat.card (IsLocalRing.ResidueField O) : ℕ) : ℚ) R ∧
            projectiveDensity O n σ = ENNReal.ofReal ((RatFunc.eval (RingHom.id ℚ)
              ((Nat.card (IsLocalRing.ResidueField O) : ℕ) : ℚ) R : ℚ) : ℝ)) := by sorry
