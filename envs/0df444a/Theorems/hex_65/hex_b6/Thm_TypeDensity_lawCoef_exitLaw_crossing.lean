-- Prove2me | Theorems.hex_65.hex_b6.Thm_TypeDensity_lawCoef_exitLaw_crossing
-- name    : TypeDensity.lawCoef_exitLaw_crossing
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:15:16.027982+00:00
-- url     : https://prove2.me/theorems/65b62210-f8f0-4b2b-80c8-7aa9740e40b9
-- title:
--   The exit law of `T(a,b;c,h)` regrouped by divisor degree `d` and tangent depths `rt`, `rx` into crossing-child laws and pattern sums `patternSum (-1) (a+b) (ac+bh) (d-rt-rx)`.
-- statement:
--   The exit law of `T(a,b;c,h)` is regrouped by divisor degree `d` and tangent depths `rt`, `rx` into crossing-child laws and pattern sums `patternSum (-1) (a+b) (ac+bh) (d-rt-rx)`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L315-L347

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_71.hex_df.Thm_TypeDensity_children_valid
import Theorems.hex_28.hex_dc.Thm_TypeDensity_adamsRat_X
import Theorems.hex_91.hex_50.Thm_TypeDensity_sum_allowedPatterns_crossing
import Theorems.hex_ef.hex_9e.Thm_TypeDensity_lawWf_stateLaw
import Theorems.hex_a0.hex_5e.Thm_TypeDensity_wf_subst_and_rational_subst
import Theorems.hex_20.hex_38.Thm_TypeDensity_lawCoef_otherChildren
import Theorems.hex_6c.hex_2b.Thm_TypeDensity_sum_patterns_scalar_mul_eq_patternSum
import Theorems.hex_cb.hex_aa.Thm_TypeDensity_Expr_wf_pow
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
import Theorems.hex_6a.hex_7e.Thm_TypeDensity_Expr_rational_var
import Theorems.hex_46.hex_54.Thm_TypeDensity_lawCoef_lawScale
import Theorems.hex_e1.hex_35.Thm_TypeDensity_lawCoef_flatMap
import Theorems.hex_50.hex_7a.Thm_TypeDensity_lawCoef_lawProd
import Theorems.hex_5d.hex_03.Thm_TypeDensity_Expr_rational_pow
import Theorems.hex_5e.hex_0e.Thm_TypeDensity_adamsCoef_single
import Theorems.hex_3a.hex_3e.Thm_TypeDensity_adamsCoef_one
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

theorem TypeDensity.lawCoef_exitLaw_crossing (a b c h : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) :
    lawCoef (exitLaw (State.crossing a b c h)) = ∑ d ∈ Finset.Icc 1 (min c h),
        ∑ rt ∈ Finset.range (d + 1), ∑ rx ∈ Finset.range (d + 1),
        (if ((0 < rt ↔ d < c) ∧ (0 < rx ↔ d < h) ∧ rt + rx ≤ d) then scalar
        (divisorProbability (State.crossing a b c h) d).rational *
        ((if rt = 0 then 1 else lawCoef (stateLaw (State.crossing (a + b) a rt (c - d)))) *
        (if rx = 0 then 1 else lawCoef (stateLaw (State.crossing (a + b) b rx (h - d)))) *
        patternSum (-1) (a + b) (a * c + b * h) (d - rt - rx)) else 0) := by sorry
