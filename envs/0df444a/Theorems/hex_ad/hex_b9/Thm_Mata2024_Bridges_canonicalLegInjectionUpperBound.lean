-- Prove2me | Theorems.hex_ad.hex_b9.Thm_Mata2024_Bridges_canonicalLegInjectionUpperBound
-- name    : Mata2024.Bridges.canonicalLegInjectionUpperBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:29.256465+00:00
-- url     : https://prove2.me/theorems/adb94fe5-6b04-5b88-a080-61116329f658
-- title:
--   Leg injection cash is bounded by the fixed benchmark plus initial deficit
-- statement:
--   Leg injection cash is bounded by the fixed benchmark plus initial deficit. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalLegInjectionUpperBound (Y : ℝ≥0→ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a z : ℝ) (s h : ℝ≥0) (hs : s ≤ h)
    (ha : 0 < a ∨ a=0 ∧ LocallyBoundedVariationOn Y univ) (B : ℝ≥0∞) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    let r (z : ℝ) (t : ℝ≥0) := if 0 < a then Rst (G z) a (t:ℝ)
      else (variationOnFromTo Y univ 0 t-Y t)/2+max (-z) 0
    ENNReal.ofReal (r 0 h) ≤ B →
      ENNReal.ofReal (r z s) ≤ B+ENNReal.ofReal (max 0 (-z)) := by sorry
