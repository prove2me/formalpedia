-- Prove2me | Theorems.hex_54.hex_d1.Thm_TypeDensity_repeated_root_one_chart_atlas
-- name    : TypeDensity.repeated_root_one_chart_atlas
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:31:33.658985+00:00
-- url     : https://prove2.me/theorems/54d1dac3-e7d4-4ae4-b6e9-f7e554776dcc
-- title:
--   The state `single 1 r` on the concrete surface `(1, 1, 0)` admits a one-chart ideal atlas, with chart `x^r` and basis `(x^i)`, whose state measure is `q⁻ʳ` times the pushforward of the coefficient mea
-- statement:
--   The state `single 1 r` on the concrete surface `(1, 1, 0)` admits a one-chart ideal atlas, with chart `x^r` and basis `(x^i)`, whose state measure is `q⁻ʳ` times the pushforward of the coefficient measure under the coordinate ideal map.
-- source:
--   TypeDensity/Recursion/OrderDefect.lean#L786-L866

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
import Theorems.hex_03.hex_88.Thm_TypeDensity_special_fiber_single_contact_regular
import Theorems.hex_bd.hex_1c.Thm_TypeDensity_division_linear_equivalence
import Theorems.hex_c4.hex_de.Thm_TypeDensity_single_residue_ideal_count
import Theorems.hex_7f.hex_b5.Thm_TypeDensity_series_quotient_equiv_adjoinRoot
import Theorems.hex_f3.hex_97.Thm_TypeDensity_concrete_surface_residue_regular_of_special_fiber
import Theorems.hex_67.hex_82.Thm_TypeDensity_concrete_surface_special_fiber_equiv_parameters
import Theorems.hex_75.hex_cd.Thm_TypeDensity_concrete_single_state_eq_union_cells
import Theorems.hex_87.hex_b7.Thm_TypeDensity_concrete_surface_special_fiber_equiv
import Theorems.hex_fb.hex_55.Thm_TypeDensity_axisQuotientLength_eq_top
import Theorems.hex_8b.hex_41.Thm_TypeDensity_axisQuotientLength_eq
import Theorems.hex_74.hex_9a.Thm_TypeDensity_contact_fiberT_eq_axisQuotientLength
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
open scoped BigOperators ENNReal TensorProduct

theorem TypeDensity.repeated_root_one_chart_atlas (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Finite (IsLocalRing.ResidueField O)] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (pi : O) (hpi : Irreducible pi)
    [IsDomain (ConcreteSurface O pi 1 1 0)] [IsRegularLocalRing (ConcreteSurface O pi 1 1 0)]
    (S : SurfaceData O (ConcreteSurface O pi 1 1 0)) (hSpi : S.pi = pi)
    (hSt : S.t = surfaceT O pi 1 1 0) (hSa : S.a = 1)
    (hSb : S.b = 0) (r : ℕ) (hr : 0 < r) :
    ∃ A : IdealAtlas O (ConcreteSurface O pi 1 1 0) S.pi (State.single 1 r).degree
      (surfaceStateSet O (ConcreteSurface O pi 1 1 0) S (State.single 1 r)),
    ∃ i₀ : A.ι, (∀ i, i = i₀) ∧
    (A.chart i₀).f = (surfaceX O pi 1 1 0) ^ (State.single 1 r).degree ∧
    (A.chart i₀).b = (fun i : Fin (State.single 1 r).degree ↦ (surfaceX O pi 1 1 0) ^ i.val) ∧
    (letI : MeasurableSpace (Ideal (ConcreteSurface O pi 1 1 0)) :=
      idealChartSigma O (ConcreteSurface O pi 1 1 0) S.pi
    stateMeasure O (ConcreteSurface O pi 1 1 0) S.pi (State.single 1 r).degree
      (Nat.card (IsLocalRing.ResidueField O)) A =
    ((Nat.card (IsLocalRing.ResidueField O) : ℝ≥0∞)⁻¹ ^ (State.single 1 r).degree) •
      (coefficientMeasure O (State.single 1 r).degree).map
        (coordinateIdeal S.pi ((surfaceX O pi 1 1 0) ^ (State.single 1 r).degree)
          (fun i : Fin (State.single 1 r).degree ↦ (surfaceX O pi 1 1 0) ^ i.val))) := by sorry
