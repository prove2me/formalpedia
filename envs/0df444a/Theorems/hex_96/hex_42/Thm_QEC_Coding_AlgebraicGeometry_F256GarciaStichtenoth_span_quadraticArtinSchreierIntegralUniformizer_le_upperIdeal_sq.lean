-- Prove2me | Theorems.hex_96.hex_42.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_span_quadraticArtinSchreierIntegralUniformizer_le_upperIdeal_sq
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.span_quadraticArtinSchreierIntegralUniformizer_le_upperIdeal_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T14:48:21.625385+00:00
-- url     : https://prove2.me/theorems/96429ce4-8d04-4d58-84df-d90d107dc904
-- title:
--   F256 Garcia Stichtenoth: span quadratic Artin Schreier Integral Uniformizer le upper Ideal sq
-- statement:
--   The F256 Garcia Stichtenoth construction uses the span quadratic Artin Schreier Integral Uniformizer le upper Ideal sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/QuadraticStepDifferent.lean#L217-L241
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/QuadraticStepDifferent.lean#L217-L241

import Definitions.hex_d6.hex_37.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticStep
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Definitions.hex_f9.hex_17.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticStepDifferent
set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K : Type*} [Field K] [Algebra F256 K]

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.span_quadraticArtinSchreierIntegralUniformizer_le_upperIdeal_sq
    (P : GlobalPlace F256 K) (a : K) (ha : P.order a = -1) :
    Ideal.span
        ({quadraticArtinSchreierIntegralUniformizer P a ha} :
          Set (QuadraticArtinSchreierIntegralClosure P a ha)) ≤
      (quadraticArtinSchreierUpperIdeal P a ha) ^ 2 := by sorry
