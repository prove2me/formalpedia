-- Prove2me | Theorems.hex_b5.hex_b4.Thm_TypeDensity_lawCoef_globalLaw_true
-- name    : TypeDensity.lawCoef_globalLaw_true
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:25:11.415531+00:00
-- url     : https://prove2.me/theorems/b5b44032-1f62-4104-bd3e-4f9c7b5bb133
-- title:
--   The global projective law is the pattern sum `patternSum 1 1 n n` divided by `1 + q + ⋯ + qⁿ`.
-- statement:
--   The global projective law is the pattern sum `patternSum 1 1 n n` divided by `1 + q + ⋯ + qⁿ`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L371-L380

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_a9.hex_3b.Thm_TypeDensity_lawCoef_residue_flatMap
import Theorems.hex_e5.hex_3b.Thm_TypeDensity_Expr_rational_inv
import Theorems.hex_46.hex_54.Thm_TypeDensity_lawCoef_lawScale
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

theorem TypeDensity.lawCoef_globalLaw_true (n : ℕ) :
    lawCoef (globalLaw true n) =
      scalar (((projectiveNormalizer n).rational)⁻¹) * patternSum 1 1 n n := by sorry
