-- Prove2me | Theorems.hex_76.hex_17.Thm_TypeDensity_rational_divisorCount
-- name    : TypeDensity.rational_divisorCount
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:32:32.607087+00:00
-- url     : https://prove2.me/theorems/7617cef9-8b45-426c-9d7d-1d6c47ecf584
-- title:
--   The rational function of the divisor count of a pattern `m`: a product over rows `i` of generalized binomial coefficients in `availablePoints ε (i+1)`.
-- statement:
--   The rational function of the divisor count of a pattern `m` is a product over rows `i` of generalized binomial coefficients in `availablePoints ε (i+1)`.
-- source:
--   TypeDensity/Reciprocity/Plethysm.lean#L933-L966

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Theorems.hex_cb.hex_aa.Thm_TypeDensity_Expr_wf_pow
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
import Theorems.hex_fe.hex_51.Thm_TypeDensity_Expr_rational_const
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

theorem TypeDensity.rational_divisorCount (N : ℕ) (ε : ℤ) (m : Pattern N) :
    (divisorCount ε m).rational = ∏ i : Fin N, ((∏ j ∈ Finset.range (∑ j : Fin N, (m (i, j)).val),
        ((availablePoints ε (i.val + 1)).rational - RatFunc.C (j : ℚ))) *
        RatFunc.C (1 / (∏ j : Fin N, ((Nat.factorial (m (i, j)).val : ℕ) : ℚ)))) := by sorry
