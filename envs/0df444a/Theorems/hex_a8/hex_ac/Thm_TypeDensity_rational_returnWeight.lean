-- Prove2me | Theorems.hex_a8.hex_ac.Thm_TypeDensity_rational_returnWeight
-- name    : TypeDensity.rational_returnWeight
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:19:58.451984+00:00
-- url     : https://prove2.me/theorems/a8ac0dcc-05e0-401f-97d8-8cb6aaf92de8
-- title:
--   The return weight is `q · q^{-tri c}`.
-- statement:
--   The return weight is `q · q^{-tri c}`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L430-L434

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

theorem TypeDensity.rational_returnWeight (c : ℕ) :
    (returnWeight c).rational = (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ tri c)⁻¹ := by sorry
