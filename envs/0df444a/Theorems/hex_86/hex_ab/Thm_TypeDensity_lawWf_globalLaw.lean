-- Prove2me | Theorems.hex_86.hex_ab.Thm_TypeDensity_lawWf_globalLaw
-- name    : TypeDensity.lawWf_globalLaw
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:00:40.281111+00:00
-- url     : https://prove2.me/theorems/86abc85e-c16e-4d43-87e1-267b161db3a4
-- title:
--   The global laws consist of well-formed expressions.
-- statement:
--   The global laws consist of well-formed expressions.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L156-L158

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_cc.hex_35.Thm_TypeDensity_global_law_safe
import Theorems.hex_f7.hex_ec.Thm_TypeDensity_LawSafe_lawWf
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

theorem TypeDensity.lawWf_globalLaw (ε : Bool) (n : ℕ) : LawWf (globalLaw ε n) := by sorry
