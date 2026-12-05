-- Prove2me | Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
-- name    : Kyprianou.Ch08.StageB.positivePhysicalClockAtomlessAndFiniteRestriction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:17:53.665524+00:00
-- url     : https://prove2.me/theorems/d9e0d153-d604-5153-9750-4b4925dfa7ae
-- title:
--   Positive physical clock is atomless and matches its finite windows
-- statement:
--   The physical Lebesgue clock on nonnegative real times, obtained by pushing forward Lebesgue measure restricted to the nonnegative ray, has no atoms. Restricting it to a closed window from zero to a finite horizon is the same as pushing forward real Lebesgue measure restricted to that window.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

/-- Positive physical time pushed to nonnegative real time is atomless;
    restricting this clock at a finite horizon agrees with pushing
    forward ordinary Lebesgue measure on the corresponding real interval. -/

theorem Kyprianou.Ch08.StageB.positivePhysicalClockAtomlessAndFiniteRestriction :
    let ν := ((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal
    NullSingletonClass ν ∧
      ∀ H : ℝ≥0, ν.restrict (Iic H) =
        ((volume : Measure ℝ).restrict (Icc 0 (H : ℝ))).map Real.toNNReal := by sorry
