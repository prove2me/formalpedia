-- Prove2me | Theorems.hex_76.hex_84.Thm_TypeDensity_concrete_curve_order_index
-- name    : TypeDensity.concrete_curve_order_index
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:45:44.844488+00:00
-- url     : https://prove2.me/theorems/768416e0-775b-4c37-a945-0e5025846817
-- title:
--   For a concrete surface, the child-order map is `O`-linear with kernel `(f)` and cokernel of length `binom(d, 2)`, where `d` is the curve degree.
-- statement:
--   For a concrete surface, the child-order map is `O`-linear with kernel `(f)` and cokernel of length `binom(d, 2)`, where `d` is the curve degree.
-- source:
--   TypeDensity/Measure/MemberCharts.lean#L539-L598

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
import Definitions.hex_bf.hex_cd.Def_TypeDensity_Blowup_TwoChartCurveData
import Definitions.hex_f1.hex_8e.Def_TypeDensity_Surfaces_ConcreteAtlas
import Definitions.hex_aa.hex_70.Def_TypeDensity_Recursion_Members
import Definitions.hex_00.hex_f2.Def_TypeDensity_Measure_MemberCharts
import Theorems.hex_fa.hex_84.Thm_TypeDensity_surface_to_curve_limit_exists
import Theorems.hex_ae.hex_c9.Thm_TypeDensity_child_order_equiv_linear
import Theorems.hex_24.hex_6b.Thm_TypeDensity_two_chart_left_generators_regular_on_overlap
import Theorems.hex_55.hex_33.Thm_TypeDensity_child_order_index_and_kernel
import Theorems.hex_50.hex_06.Thm_TypeDensity_concrete_surface_isAdicComplete_parameterIdeal
import Theorems.hex_23.hex_65.Thm_TypeDensity_two_chart_datum_concrete_instances
import Theorems.hex_75.hex_6e.Thm_TypeDensity_concrete_surface_isNoetherianRing
import Theorems.hex_bf.hex_a2.Thm_TypeDensity_ideal_closed_noetherian_local
import Theorems.hex_da.hex_9e.Thm_TypeDensity_concrete_surface_quotient_parameters_equiv
import Theorems.hex_be.hex_96.Thm_TypeDensity_concrete_surface_parameterIdeal_isMaximal
import Theorems.hex_be.hex_2e.Thm_TypeDensity_concrete_surface_maximalIdeal_eq
import Theorems.hex_83.hex_d0.Thm_TypeDensity_concrete_surface_isLocalRing
import Theorems.hex_e1.hex_b3.Thm_TypeDensity_blowupChart_concrete_isNoetherianRing
import Theorems.hex_5d.hex_dd.Thm_TypeDensity_concrete_surface_regular_pair_tx
import Theorems.hex_15.hex_45.Thm_TypeDensity_concrete_surface_regular_pair_xt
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
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)] (pi : O)
  (hpi : Irreducible pi) (u : (TwoSeries O)ˣ) (a b : ℕ) (ha : 0 < a)
include hpi ha

theorem TypeDensity.concrete_curve_order_index (beta : BlowupRestriction (ConcreteSurface O pi u a b) (surfaceT O pi u a b) (surfaceX O pi u a b))
    (D : TwoChartCurveData (ConcreteSurface O pi u a b) (surfaceT O pi u a b) (surfaceX O pi u a b) beta) (f : (ConcreteSurface O pi u a b)) (G : GluedGenerators (ConcreteSurface O pi u a b) (surfaceT O pi u a b) (surfaceX O pi u a b) beta (curveDataDegree D))
    (hf : ∀ j : ℕ, surfaceToCechInput (ConcreteSurface O pi u a b) (surfaceT O pi u a b) (surfaceX O pi u a b) j f =
      (cechInputLattice (ConcreteSurface O pi u a b) (surfaceT O pi u a b) (surfaceX O pi u a b) j).mkQ (gluedFunctionPair (ConcreteSurface O pi u a b) (surfaceT O pi u a b) (surfaceX O pi u a b) G j))
    (hG : ∀ j : ℕ,
      Ideal.span {Ideal.Quotient.mk ((chartExceptional (ConcreteSurface O pi u a b) (surfaceT O pi u a b) (surfaceX O pi u a b))^j) (G.left j)} =
        leftLevelKernel D j ∧
      Ideal.span {Ideal.Quotient.mk ((chartExceptional (ConcreteSurface O pi u a b) (surfaceX O pi u a b) (surfaceT O pi u a b))^j) (G.right j)} =
        rightLevelKernel D j) :
    (letI : ∀ p : AllPoints D, Algebra O (localRing D p) :=
      fun p => ((localFromSurface D p).comp (algebraMap O (ConcreteSurface O pi u a b))).toAlgebra;
        ∃ φ : (ConcreteSurface O pi u a b) →ₗ[O] childOrder D, (∀ r : (ConcreteSurface O pi u a b), φ r = childOrderMap D r) ∧
        RingHom.ker (childOrderMap D) = Ideal.span {f} ∧
        Module.length O (childOrder D ⧸ LinearMap.range φ) =
        (chooseTwo (curveDataDegree D) : ℕ∞)) := by sorry
