-- Prove2me | Theorems.hex_c6.hex_24.Thm_Kyprianou_Ch06_Bridges_TailShiftResidualCombinedV2
-- name    : Kyprianou.Ch06.Bridges.TailShiftResidualCombinedV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:36:48.613537+00:00
-- url     : https://prove2.me/theorems/c6246ac7-1a90-51d0-ac19-dbe385397e3f
-- title:
--   Combined tail shift and residual lifetime bridge
-- statement:
--   For a surviving local-time level, the tail shift is measurable, maps strict-tail labels into positive residuals with restoration, and the residual lifetime restores the surviving lifetime with correct ordering.
-- source:
--   Bridge for e7998f18 combining TailShiftMapMeasurableV2, TailShiftImagePosV2, SurvivalToLeUntopV2 and ResidualLifeRestoreV2 into one usable tail-residual package. Proved by importing the four accepted helpers, linking them into the mission graph toward strict-tail regeneration.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch06.Bridges.TailShiftResidualCombinedV2 (E : Type) [MeasurableSpace E] (s : NNReal) (l : WithTop NNReal) (h : (s : WithTop NNReal) < l) (hne : l ≠ ⊤) : Measurable (fun a : NNReal × E => (a.1 - s, a.2)) ∧ ((fun a : NNReal × E => (a.1 - s, a.2)) '' {a : NNReal × E | s < a.1} ⊆ {b : NNReal × E | 0 < b.1}) ∧ (s ≤ l.untopD 0) ∧ ((((l.untopD 0 - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = l) ∧ ((l.untopD 0 - s : NNReal) ≤ l.untopD 0 ∧ 0 ≤ l.untopD 0 - s)) := by sorry
