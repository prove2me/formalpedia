-- Prove2me | Theorems.hex_92.hex_02.Thm_Kyprianou_Ch06_Bridges_shiftMapMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.shiftMapMeasurableV2
-- status  : Disproved
-- author  : @WillR
-- created : 2026-12-01T17:12:01.966476+00:00
-- url     : https://prove2.me/theorems/92023494-b2e1-5b11-b0ba-49820d8cc954
-- title:
--   Shift map on excursion labels is measurable
-- statement:
--   Subtracting a fixed local-time level from the label coordinate is measurable. This justifies the shifted tail configuration map used in strict-tail regeneration.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Measurability step for parent e7998f18.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.shiftMapMeasurableV2
    (s : NNReal) [MeasurableSpace (NNReal × WithTop NNReal)] : Measurable (fun a : NNReal × WithTop NNReal => (a.1 - s, a.2)) := by
  sorry
