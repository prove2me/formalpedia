-- Prove2me | Theorems.hex_61.hex_fa.Thm_HKOT23_FiniteDecoder_rounded_estimator_event_measurable
-- name    : HKOT23.FiniteDecoder.rounded_estimator_event_measurable
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:49:45.624929+00:00
-- url     : https://prove2.me/theorems/61fac208-7440-5742-9fc8-ba8b9bef847e
-- title:
--   Measurability of the rounded matrix-estimator event
-- statement:
--   For any fixed reference matrix and threshold, the operator-norm deviation event for the finite dyadically rounded HKOT estimator is Borel. The rounding is truncation toward zero on the real and imaginary parts of each outcome projector.
-- source:
--   Physical and arithmetic implementation of the finite tomography protocol in https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles

set_option autoImplicit false
set_option maxHeartbeats 6000000

set_option linter.all false

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

theorem HKOT23.FiniteDecoder.rounded_estimator_event_measurable (d m f : ℕ) (B : Matrix (Fin d) (Fin d) ℂ) (r : ℝ) :
    let chopR (x : ℝ) : ℤ := if x < 0 then -⌊(2:ℝ)^f*(-x)⌋ else ⌊(2:ℝ)^f*x⌋
    let R (V : Matrix.unitaryGroup (Fin d) ℂ × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
      fun i j => ((2:ℂ)^f)⁻¹ *
        ((chopR (HKOT23.columnProjector V.1.val V.2 i j).re : ℂ) +
          (chopR (HKOT23.columnProjector V.1.val V.2 i j).im : ℂ)*Complex.I)
    MeasurableSet {x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d |
      2*r < ‖B-(((d:ℝ)+1)/(m:ℝ)) • (∑ t, R (x t)) + 1‖} := by sorry
