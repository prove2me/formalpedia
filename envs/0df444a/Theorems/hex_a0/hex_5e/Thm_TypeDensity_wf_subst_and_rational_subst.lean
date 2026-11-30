-- Prove2me | Theorems.hex_a0.hex_5e.Thm_TypeDensity_wf_subst_and_rational_subst
-- name    : TypeDensity.wf_subst_and_rational_subst
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:19:48.015783+00:00
-- url     : https://prove2.me/theorems/a05e3e05-6034-401f-8f20-dfff5fe14e6c
-- title:
--   Substituting a well-formed expression `e` for the variable, where `e.rational = φ(q)` for a ring endomorphism `φ` of `ℚ(q)`, preserves well-formedness and acts on rational functions as `φ` (the two fa
-- statement:
--   Substituting a well-formed expression `e` for the variable, where `e.rational = φ(q)` for a ring endomorphism `φ` of `ℚ(q)`, preserves well-formedness and acts on rational functions as `φ` (the two facts are proved by a joint induction).
-- source:
--   TypeDensity/Reciprocity/Patterns.lean#L172-L206

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Definitions.hex_8d.hex_8f.Def_TypeDensity_Reciprocity_Quantum
import Definitions.hex_a9.hex_c3.Def_TypeDensity_Reciprocity_Patterns
import Theorems.hex_22.hex_0f.Thm_TypeDensity_Expr_fraction_snd_ne_zero
import Theorems.hex_aa.hex_29.Thm_TypeDensity_Expr_rational_add
import Theorems.hex_35.hex_86.Thm_TypeDensity_Expr_rational_mul
import Theorems.hex_e5.hex_3b.Thm_TypeDensity_Expr_rational_inv
import Theorems.hex_fe.hex_51.Thm_TypeDensity_Expr_rational_const
import Theorems.hex_6a.hex_7e.Thm_TypeDensity_Expr_rational_var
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

theorem TypeDensity.wf_subst_and_rational_subst (e : Expr) (he : e.wf) (φ : RatFunc ℚ →+* RatFunc ℚ)
    (hX : e.rational = φ RatFunc.X) (x : Expr) (hx : x.wf) :
    (x.subst e).wf ∧ (x.subst e).rational = φ x.rational := by sorry
