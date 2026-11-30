-- Prove2me | Theorems.hex_a9.hex_1b.Thm_TypeDensity_lawCoef_stateLaw_crossing_comm
-- name    : TypeDensity.lawCoef_stateLaw_crossing_comm
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T15:26:04.124735+00:00
-- url     : https://prove2.me/theorems/a91ba24c-085f-4a38-8564-f45ffd2d4b63
-- title:
--   The law of a crossing state is symmetric under exchanging the two branches: `F_{T(a,b;c,h)} = F_{T(b,a;h,c)}`.
-- statement:
--   The law of a crossing state is symmetric under exchanging the two branches: `F_{T(a,b;c,h)} = F_{T(b,a;h,c)}`.
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L564-L588

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_91.hex_cf.Thm_TypeDensity_state_law_unfold
import Theorems.hex_65.hex_b6.Thm_TypeDensity_lawCoef_exitLaw_crossing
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

theorem TypeDensity.lawCoef_stateLaw_crossing_comm (a b c h : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) :
    lawCoef (stateLaw (State.crossing a b c h)) = lawCoef (stateLaw (State.crossing b a h c)) := by sorry
