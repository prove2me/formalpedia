-- Prove2me | Theorems.hex_7b.hex_5e.Thm_QEC_Coding_FiberBundle_RandomBase_variable_degree_lower_window
-- name    : QEC.Coding.FiberBundle.RandomBase.variable_degree_lower_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T20:33:47.207479+00:00
-- url     : https://prove2.me/theorems/7b5e5551-61f1-4d43-9d61-650c40ccecfe
-- title:
--   Random Base: variable degree lower window
-- statement:
--   The HHO20 lower variable-degree window has exponentially small failure.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase.lean#L633-L652
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/RandomBase.lean#L633-L652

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

theorem QEC.Coding.FiberBundle.RandomBase.variable_degree_lower_window
    (r Delta : Nat) (hr : 0 < r) (hDelta : Delta ≤ 4 * r)
    (b : Fin (4 * r)) :
    (distribution r Delta hDelta).toMeasure.real
        {sample | (variableDegree sample b : Real) ≤ 74 * Delta / 100} ≤
      Real.exp (-(Delta : Real) / 32000) := by sorry
