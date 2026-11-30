-- Prove2me | Theorems.hex_57.hex_02.Thm_TypeDensity_rational_eminusOne
-- name    : TypeDensity.rational_eminusOne
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:32:30.415181+00:00
-- url     : https://prove2.me/theorems/5702062b-e892-4558-bf42-d6703bd24191
-- title:
--   The rational function of `eminusOne` is `q - 1`.
-- statement:
--   The rational function of `eminusOne` is `q - 1`.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L926-L931

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_fe.hex_51.Thm_TypeDensity_Expr_rational_const
import Theorems.hex_6a.hex_7e.Thm_TypeDensity_Expr_rational_var
import Theorems.hex_ba.hex_90.Thm_TypeDensity_Expr_rational_sub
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

theorem TypeDensity.rational_eminusOne : eminusOne.rational = (RatFunc.X : RatFunc ℚ) - 1 := by sorry
