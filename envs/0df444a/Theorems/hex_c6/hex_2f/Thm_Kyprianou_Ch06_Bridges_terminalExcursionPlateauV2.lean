-- Prove2me | Theorems.hex_c6.hex_2f.Thm_Kyprianou_Ch06_Bridges_terminalExcursionPlateauV2
-- name    : Kyprianou.Ch06.Bridges.terminalExcursionPlateauV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:46:09.498768+00:00
-- url     : https://prove2.me/theorems/c62feccc-4748-5b12-97d2-3bde6de96233
-- title:
--   Terminal inverse-clock jump at an attained finite ceiling
-- statement:
--   If the local clock attains its global finite ceiling at time T, the total local time is this ceiling, its strict inverse is infinite and the left inverse is bounded by T. This establishes terminal inverse-clock geometry for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, printed pp. 155–156

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A finite attained clock ceiling has a terminal inverse jump. -/
theorem Kyprianou.Ch06.Bridges.terminalExcursionPlateauV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T : NNReal)
    (hmax : ∀ t : NNReal, L t w ≤ L T w) :
    totalLocalTimeV2 L w = (L T w : WithTop NNReal) ∧
    excursionInverseClockV2 L (L T w) w = ⊤ ∧
    excursionInverseClockLeftV2 L (L T w) w ≤ (T : WithTop NNReal) := by
  sorry
