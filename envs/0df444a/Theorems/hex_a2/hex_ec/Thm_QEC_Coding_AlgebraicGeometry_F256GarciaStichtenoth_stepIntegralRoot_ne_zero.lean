-- Prove2me | Theorems.hex_a2.hex_ec.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_stepIntegralRoot_ne_zero
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepIntegralRoot_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T14:48:48.810717+00:00
-- url     : https://prove2.me/theorems/a2ec980c-f05c-4b55-8dae-73e3031cdc0e
-- title:
--   F256 Garcia Stichtenoth: step Integral Root ne zero
-- statement:
--   The F256 Garcia Stichtenoth construction uses the step Integral Root ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/PlaceStep.lean#L289-L296
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/PlaceStep.lean#L289-L296

import Definitions.hex_d7.hex_e6.Def_QEC_Coding_AlgebraicGeometry_Towers_Step
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.GoingUp
import Definitions.hex_b0.hex_72.Def_QEC_Coding_AlgebraicGeometry_Towers_PlaceStep
set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K : Type*} [Field K] [Algebra F256 K]

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.stepIntegralRoot_ne_zero
    (P : GlobalPlace F256 K) (x : K) (hx : P.order x = -1) :
    stepIntegralRoot P x hx ≠ 0 := by sorry
