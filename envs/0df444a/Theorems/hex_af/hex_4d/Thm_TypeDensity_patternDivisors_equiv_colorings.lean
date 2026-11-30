-- Prove2me | Theorems.hex_af.hex_4d.Thm_TypeDensity_patternDivisors_equiv_colorings
-- name    : TypeDensity.patternDivisors_equiv_colorings
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:29:15.461017+00:00
-- url     : https://prove2.me/theorems/af4d2de0-fbbe-4db5-aec4-68f3e34c6e19
-- title:
--   Over a finite field, the exceptional divisors with tangent pattern `P` are in bijection with tuples, indexed by degrees `i + 1`, of colorings of the nonboundary directions of that degree by `Fin s.deg
-- statement:
--   Over a finite field, the exceptional divisors with tangent pattern `P` are in bijection with tuples, indexed by degrees `i + 1`, of colorings of the nonboundary directions of that degree by `Fin s.degree ⊕ none` with color counts `P.other (i, j)`.
-- source:
--   TypeDensity/Formula/PatternCounts.lean#L494-L507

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
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.patternDivisors_equiv_colorings (k : Type) [Field k] [Finite k] (s : State)
    (P : TangentPattern s.degree) (hP : P.rt.val + P.rx.val + patternWeight P.other = P.d.val)
    (hrx : ∀ a c, s = State.single a c → P.rx.val = 0) :
    Nonempty (patternDivisors k s P ≃ ∀ i : Fin s.degree,
      {f : {Q : ClosedDirection k // Q ∉ boundaryDirections k s ∧
          directionDegree k Q = i.val + 1} → Option (Fin s.degree) //
        ∀ j : Fin s.degree, Nat.card {Q // f Q = some j} = (P.other (i, j)).val}) := by sorry
