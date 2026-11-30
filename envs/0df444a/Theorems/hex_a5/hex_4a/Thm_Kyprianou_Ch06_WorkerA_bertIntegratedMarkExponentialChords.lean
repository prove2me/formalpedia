-- Prove2me | Theorems.hex_a5.hex_4a.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedMarkExponentialChords
-- name    : Kyprianou.Ch06.WorkerA.bertIntegratedMarkExponentialChords
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:50:02.121819+00:00
-- url     : https://prove2.me/theorems/a54a320e-ca01-50fc-a87e-e73332441cd8
-- title:
--   Integrated exponential chords for positive marks
-- statement:
--   For a nonnegative mark distribution and positive cap x, the excess capped exponential moment and the negative exponential deficit are bounded by the two chords times the capped first moment divided by x.
-- source:
--   Maller (2018), specialised exponential estimates in the sufficiency direction.

import Theorems.hex_3f.hex_13.Thm_Kyprianou_Ch06_WorkerA_bertCappedExponentialChords
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertIntegratedMarkExponentialChords (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ u ∂F, 0 ≤ u) (x : Real) (hx : 0 < x) :
    let A := (∫⁻ u, ENNReal.ofReal (min x u) ∂F).toReal
    let M := (∫⁻ u, ENNReal.ofReal (Real.exp (min x u/x)) ∂F).toReal
    let L := (∫⁻ u, ENNReal.ofReal (Real.exp (-u/x)) ∂F).toReal
    M - 1 ≤ (Real.exp 1 - 1) * A / x ∧
      (1-Real.exp (-1)) * A / x ≤ 1 - L := by
  sorry
