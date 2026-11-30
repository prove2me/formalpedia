-- Prove2me | Theorems.hex_d5.hex_ab.Thm_TypeDensity_rational_divisorProbability_single
-- name    : TypeDensity.rational_divisorProbability_single
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:44:48.088323+00:00
-- url     : https://prove2.me/theorems/d5ab2dae-dfa3-4261-9ef0-7b58189eac0a
-- title:
--   The divisor probability of `S(a;c)` at degree `d` is `q^{-tri d} (q-1)^{[d < c]}`.
-- statement:
--   The divisor probability of `S(a;c)` at degree `d` is `q^{-tri d} (q-1)^{[d < c]}`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L410-L416

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
import Theorems.hex_e5.hex_3b.Thm_TypeDensity_Expr_rational_inv
import Theorems.hex_6a.hex_7e.Thm_TypeDensity_Expr_rational_var
import Theorems.hex_5d.hex_03.Thm_TypeDensity_Expr_rational_pow
import Theorems.hex_57.hex_02.Thm_TypeDensity_rational_eminusOne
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
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.rational_divisorProbability_single (a c d : ℕ) :
    (divisorProbability (State.single a c) d).rational =
      ((RatFunc.X : RatFunc ℚ) ^ tri d)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) - 1) ^ (if d < c then 1 else 0) := by sorry
