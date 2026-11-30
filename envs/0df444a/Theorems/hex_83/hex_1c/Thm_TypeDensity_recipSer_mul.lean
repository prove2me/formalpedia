-- Prove2me | Theorems.hex_83.hex_1c.Thm_TypeDensity_recipSer_mul
-- name    : TypeDensity.recipSer_mul
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T13:32:03.431724+00:00
-- url     : https://prove2.me/theorems/831c9ef0-5002-4075-be5a-becb6925db49
-- title:
--   `recipSer` is multiplicative.
-- statement:
--   `recipSer` is multiplicative.
-- source:
--   TypeDensity/Reciprocity/Quantum.lean#L566-L567

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity

theorem TypeDensity.recipSer_mul (f g : Ser) : recipSer (f * g) = recipSer f * recipSer g := by sorry
