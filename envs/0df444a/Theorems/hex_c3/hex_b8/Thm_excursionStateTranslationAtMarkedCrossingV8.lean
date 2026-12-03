-- Prove2me | Theorems.hex_c3.hex_b8.Thm_excursionStateTranslationAtMarkedCrossingV8
-- name    : excursionStateTranslationAtMarkedCrossingV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:21:49.125388+00:00
-- url     : https://prove2.me/theorems/c3b8ca15-6a83-5737-b567-1c4105706304
-- title:
--   The complete excursion state translates across a marked clock crossing
-- statement:
--   Restart the process at a maximum contact where the clock jumps across a level. Subtract the level, not the clock value immediately after the jump. The restarted clock retains the overshoot, the positive labels translate by the level, the terminal mark is unchanged, and the remaining excursion configuration and lifetime are the strict tail of the original state.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Strict inverse times translate when the cut is below the clock at the restart and no earlier time has crossed the cut. -/

theorem excursionStateTranslationAtMarkedCrossingV8
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (T s : NNReal)
    (hMon : Monotone (fun t => L t w))
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s)
    (hCross : s < L T w)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w)
    (hValid : ∀ (r : NNReal) (z : ExcursionMarkDataV2),
      indexedExcursionDataV2 X L r w = some z → ValidExcursionMarkV2 z) :
    let Y (r : NNReal) (v : Ω) := X (T+r) v - X T v
    let K (r : NNReal) (v : Ω) := L (T+r) v - s
    (∀ (r : NNReal) (z : ExcursionMarkDataV2),
      indexedExcursionDataV2 Y K r w = some z → ValidExcursionMarkV2 z) ∧
    (totalLocalTimeV2 K w, terminalExcursionV2 Y K w, preterminalExcursionConfigurationV2 Y K w) =
    (if totalLocalTimeV2 L w = ⊤ then ⊤ else
      (((totalLocalTimeV2 L w).untopD 0-s : NNReal) : WithTop NNReal),
      terminalExcursionV2 X L w,
      ((preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1-s,a.2))) := by sorry
