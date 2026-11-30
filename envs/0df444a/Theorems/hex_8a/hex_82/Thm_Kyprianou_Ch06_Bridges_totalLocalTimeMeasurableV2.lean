-- Prove2me | Theorems.hex_8a.hex_82.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.totalLocalTimeMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:20:38.050569+00:00
-- url     : https://prove2.me/theorems/8a8206ac-50cc-5986-b0ce-185a21ec675d
-- title:
--   Measurability of the total local clock
-- statement:
--   The total extended local time of a nondecreasing measurable clock is measurable because integer observation times suffice.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- A nondecreasing measurable clock has measurable total local time. -/
theorem Kyprianou.Ch06.Bridges.totalLocalTimeMeasurableV2 {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal)
    (hm : ∀ w, Monotone (fun t => L t w))
    (hL : ∀ t, Measurable (L t)) :
    Measurable (totalLocalTimeV2 L) := by
  sorry
