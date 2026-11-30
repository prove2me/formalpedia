-- Prove2me | Theorems.hex_5b.hex_a7.Thm_TypeDensity_form_product_type_event_law
-- name    : TypeDensity.form_product_type_event_law
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T16:48:40.189014+00:00
-- url     : https://prove2.me/theorems/5ba7a62f-e926-4398-8bd2-b02d37500c3d
-- title:
--   **Product law.** If the factor cells have laws `Dl j`, then the product cell has law `lawProd (List.ofFn Dl)`.
-- statement:
--   **Product law.** If the factor cells have laws `Dl j`, then the product cell has law `lawProd (List.ofFn Dl)`.
-- source:
--   TypeDensity/Assembly/TypeEvents.lean#L1148-L1209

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
import Theorems.hex_fe.hex_c2.Thm_TypeDensity_formPoly_natDegree_le
import Theorems.hex_12.hex_55.Thm_TypeDensity_preimage_inter_pi_eq_biUnion
import Theorems.hex_4c.hex_59.Thm_TypeDensity_measurableSet_inter_of_bijOn
import Theorems.hex_da.hex_44.Thm_TypeDensity_measure_eq_sum_prod_of_preimage
import Theorems.hex_2f.hex_1a.Thm_TypeDensity_sum_prod_densityValue_eq_lawProd
import Theorems.hex_a3.hex_67.Thm_TypeDensity_coordinate_cylinder_clopen
import Theorems.hex_cd.hex_d9.Thm_TypeDensity_coprime_of_monic_reduction_one
import Theorems.hex_8b.hex_6d.Thm_TypeDensity_monic_polynomial_degree
import Theorems.hex_0b.hex_2f.Thm_TypeDensity_continuousOn_of_congruence_compatible
import Theorems.hex_50.hex_b3.Thm_TypeDensity_coprime_family_type_iff
import Theorems.hex_ac.hex_a7.Thm_TypeDensity_cellMeasure_cell_inter
import Theorems.hex_8a.hex_66.Thm_TypeDensity_polynomial_type_degree
import Theorems.hex_d5.hex_1c.Thm_TypeDensity_monicPolyO_map_fraction
import Theorems.hex_d6.hex_36.Thm_TypeDensity_coprime_of_coprime_residue_dvr
import Theorems.hex_4d.hex_87.Thm_TypeDensity_form_product_maps_to_and_preserves
import Theorems.hex_a0.hex_8f.Thm_TypeDensity_monic_poly_reconstruct
import Theorems.hex_0f.hex_ad.Thm_TypeDensity_normalized_form_cell_cylinder_mass
import Theorems.hex_4f.hex_e8.Thm_TypeDensity_form_cell_product_measure
import Theorems.hex_99.hex_a3.Thm_TypeDensity_form_cells_measure_preserving
import Theorems.hex_29.hex_cf.Thm_TypeDensity_polynomial_type_unique
import Theorems.hex_b8.hex_f9.Thm_TypeDensity_form_product_bijection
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
open MeasureTheory

theorem TypeDensity.form_product_type_event_law (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (htop : IsAdic (IsLocalRing.maximalIdeal O)) (L : ℕ) (d : Fin L → ℕ) (ν : ∀ j, Fin (d j + 1))
    (g : ∀ j, Fin (d j + 1) → IsLocalRing.ResidueField O) (hgν : ∀ j, g j (ν j) = 1)
    (hc : FormsCoprime d g) (μ : Fin ((∑ j, d j) + 1)) (hμ : formProd d g μ = 1)
    (inf : Fin L → Bool)
    (hclass : ∀ j, if inf j = true then (ν j = 0 ∧ g j = Pi.single 0 1) else ν j = Fin.last (d j))
    (hone : ∀ i j, inf i = true → inf j = true → i = j) (Dl : Fin L → Law)
    (hnn : ∀ (j : Fin L) (τ : FactorType), 0 ≤ (lawCoeff (Dl j) τ).eval
      (Nat.card (IsLocalRing.ResidueField O)))
    (hlaw : ∀ (j : Fin L) (τ : FactorType), MeasurableSet
      (reducedFormCell O (d j) (ν j) (g j) ∩ (if inf j = true then infinityBlockEvent O (d j) τ
      else typeEvent O (d j) τ)) ∧ cellMeasure O (d j) (reducedFormCell O (d j) (ν j) (g j))
      (if inf j = true then infinityBlockEvent O (d j) τ else typeEvent O (d j) τ) = densityValue
      (lawCoeff (Dl j) τ) (Nat.card (IsLocalRing.ResidueField O))) (σ : FactorType) :
    MeasurableSet (reducedFormCell O (∑ j, d j) μ (formProd d g) ∩
      (insertOne μ ⁻¹' affineTypeEvent O (∑ j, d j) σ)) ∧ cellMeasure O (∑ j, d j)
      (reducedFormCell O (∑ j, d j) μ (formProd d g)) (insertOne μ ⁻¹' affineTypeEvent O (∑ j, d j)
      σ) = densityValue (lawCoeff (lawProd (List.ofFn Dl)) σ)
      (Nat.card (IsLocalRing.ResidueField O)) := by sorry
