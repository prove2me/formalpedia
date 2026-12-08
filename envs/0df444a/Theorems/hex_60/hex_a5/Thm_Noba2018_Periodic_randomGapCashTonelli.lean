-- Prove2me | Theorems.hex_60.hex_a5.Thm_Noba2018_Periodic_randomGapCashTonelli
-- name    : Noba2018.Periodic.randomGapCashTonelli
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:40.35702+00:00
-- url     : https://prove2.me/theorems/60a5fe83-321b-5f4f-946a-9248324e6ee3
-- title:
--   Turn weighted observation gaps into a time integral
-- statement:
--   The expected sum of nonnegative weighted random gap lengths equals an integral over deterministic time of the expected weighted indicators of membership in those gaps.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.randomGapCashTonelli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (B T w : ℕ → Ω → ℝ)
    (hB : ∀ n, Measurable (B n)) (hT : ∀ n, Measurable (T n))
    (hw : ∀ n, Measurable (w n)) (hw0 : ∀ n ω, 0 ≤ w n ω) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (w n ω*(T n ω-B n ω)) ∂P) =
      ∫⁻ t : ℝ, ∫⁻ ω, ∑' n : ℕ,
        if B n ω ≤ t ∧ t < T n ω then ENNReal.ofReal (w n ω) else 0 ∂P := by sorry
