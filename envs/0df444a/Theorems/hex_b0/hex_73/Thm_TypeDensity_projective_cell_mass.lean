-- Prove2me | Theorems.hex_b0.hex_73.Thm_TypeDensity_projective_cell_mass
-- name    : TypeDensity.projective_cell_mass
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:44:09.280518+00:00
-- url     : https://prove2.me/theorems/b073505c-182f-4536-985d-d795d76f4d67
-- title:
--   The projective cell of a nonzero residue vector `v` is measurable, of Haar mass `(q - 1) * q⁻¹ ^ (n + 1)`.
-- statement:
--   The projective cell of a nonzero residue vector `v` is measurable, of Haar mass `(q - 1) * q⁻¹ ^ (n + 1)`.
-- source:
--   TypeDensity/Unramified/FrobeniusDescent.lean#L46-L76

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_5e.hex_4b.Def_TypeDensity_Algebra_AlgebraType
import Definitions.hex_d9.hex_50.Def_TypeDensity_Measure_AdicCylinders
import Definitions.hex_e0.hex_33.Def_TypeDensity_Measure_HenselProducts
import Definitions.hex_ec.hex_da.Def_TypeDensity_Unramified_Extension
import Definitions.hex_f2.hex_48.Def_TypeDensity_Measure_PrimitiveLocus
import Definitions.hex_c1.hex_69.Def_TypeDensity_Algebra_FactorInvariant
import Theorems.hex_ab.hex_89.Thm_TypeDensity_primitive_iff_residue_ne_zero
import Theorems.hex_21.hex_a0.Thm_TypeDensity_residue_vector_fiber_mass
import Theorems.hex_99.hex_2d.Thm_TypeDensity_scalar_class_card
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
open scoped BigOperators ENNReal

theorem TypeDensity.projective_cell_mass (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (htop : IsAdic (IsLocalRing.maximalIdeal O)) (n : ℕ)
    (v : Fin (n + 1) → IsLocalRing.ResidueField O) (hv : v ≠ 0) :
    MeasurableSet (projectiveCell O n v) ∧
      coefficientMeasure O (n+1) (projectiveCell O n v) =
        ((Nat.card (IsLocalRing.ResidueField O) : ℝ≥0∞) - 1) *
          (Nat.card (IsLocalRing.ResidueField O) : ℝ≥0∞)⁻¹ ^ (n+1) := by sorry
