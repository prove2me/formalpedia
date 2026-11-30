-- Prove2me | Theorems.hex_d2.hex_5b.Thm_TypeDensity_form_product_measurable
-- name    : TypeDensity.form_product_measurable
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:44:32.978123+00:00
-- url     : https://prove2.me/theorems/d25ba176-b6ab-4816-b4ed-04b452cbca36
-- title:
--   The reduced form-product map is Borel measurable.
-- statement:
--   The reduced form-product map is Borel measurable.
-- source:
--   TypeDensity/Unramified/HomogeneousCells.lean#L307-L375

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Theorems.hex_ab.hex_ae.Thm_TypeDensity_finite_coordinate_adic_congruence
import Theorems.hex_9b.hex_7c.Thm_TypeDensity_finite_coordinate_borel_cylinders
import Theorems.hex_0d.hex_31.Thm_TypeDensity_adic_congruence_rules
import Theorems.hex_4d.hex_87.Thm_TypeDensity_form_product_maps_to_and_preserves
import Theorems.hex_0f.hex_ad.Thm_TypeDensity_normalized_form_cell_cylinder_mass
import Theorems.hex_0f.hex_fd.Thm_TypeDensity_form_product_congruence_reflects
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
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.form_product_measurable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (htop : IsAdic (IsLocalRing.maximalIdeal O)) (ι : Type) [Fintype ι] (d : ι → ℕ)
    (ν : ∀ i, Fin (d i + 1)) (g : ∀ i, Fin (d i + 1) → IsLocalRing.ResidueField O)
    (hgν : ∀ i, g i (ν i) = 1) (hc : FormsCoprime d g) (μ : Fin ((∑ i, d i) + 1))
    (hμ : formProd d g μ = 1) :
    Measurable (reducedFormProduct O d ν g μ) := by sorry
