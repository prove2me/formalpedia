-- Prove2me | Theorems.hex_ce.hex_21.Thm_QEC_Coding_FiberBundle_RandomBase_variable_centered_sum_eq
-- name    : QEC.Coding.FiberBundle.RandomBase.variable_centered_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T20:30:24.917007+00:00
-- url     : https://prove2.me/theorems/ce218530-5a60-4f68-926e-efd7d1324e6e
-- title:
--   Random Base: variable centered sum eq
-- statement:
--   Rewrite a centered variable-incidence sum as degree minus its exact mean.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase.lean#L343-L353
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase.lean#L343-L353

import Definitions.hex_9d.hex_63.Def_QEC_Coding_FiberBundle_Core
import Definitions.hex_e0.hex_c2.Def_QEC_Coding_CSS_ParityChecks
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_85.hex_1d.Def_QEC_Coding_FiberBundle_RandomBase
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.RandomBase
open scoped BigOperators
open MeasureTheory
universe u

theorem QEC.Coding.FiberBundle.RandomBase.variable_centered_sum_eq
    (r Delta : Nat) (hr : 0 < r)
    (sample : Sample r) (b : Fin (4 * r)) :
    (∑ a : Fin (3 * r),
        (incidenceReal (a, b) sample -
          (incidenceProbability (4 * r) Delta).toReal)) =
      (variableDegree sample b : Real) - 3 * (Delta : Real) / 4 := by sorry
