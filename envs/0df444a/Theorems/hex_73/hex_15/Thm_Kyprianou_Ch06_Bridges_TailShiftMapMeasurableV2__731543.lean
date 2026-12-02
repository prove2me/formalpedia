-- Prove2me | Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
-- name    : Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:29:26.137845+00:00
-- url     : https://prove2.me/theorems/731543f3-dd03-569d-877d-05d19311bb80
-- title:
--   Tail shift map measurability and label restoration
-- statement:
--   For a fixed local-time level s, the tail shift map sending (r,z) to (r-s,z) is measurable, restores labels via (r-s)+s=r when s<=r, sends strict-tail labels to positive residuals, and preserves nonnegativity and upper bounds.
-- source:
--   Strict-tail regeneration helper for e7998f18: the tail in the target is ((config).restrict {s < .}).map (fun a => (a.1 - s, a.2)). Measurability of the shift plus label restoration (tsub_add_cancel), strict positivity (tsub_pos_of_lt) and bounds (zero_le, tsub_le_self) give the reusable shift facts needed before restrict-map commutation.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (E : Type) [MeasurableSpace E] (s : NNReal) : Measurable (fun a : NNReal × E => (a.1 - s, a.2)) ∧ (∀ a : NNReal × E, s ≤ a.1 → (a.1 - s) + s = a.1) ∧ (∀ a : NNReal × E, s < a.1 → 0 < a.1 - s) ∧ (∀ a : NNReal × E, s ≤ a.1 → 0 ≤ a.1 - s ∧ a.1 - s ≤ a.1) := by sorry
