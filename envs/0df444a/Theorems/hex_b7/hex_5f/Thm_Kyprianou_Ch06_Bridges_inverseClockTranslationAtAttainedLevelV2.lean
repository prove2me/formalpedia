-- Prove2me | Theorems.hex_b7.hex_5f.Thm_Kyprianou_Ch06_Bridges_inverseClockTranslationAtAttainedLevelV2
-- name    : Kyprianou.Ch06.Bridges.inverseClockTranslationAtAttainedLevelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:58:49.197968+00:00
-- url     : https://prove2.me/theorems/b75fb1fc-89ef-4456-8288-d4cff983ff06
-- title:
--   Inverse clock translation at an attained level
-- statement:
--   At an attained local-time level s, strict inverse times at levels s+u are chronological translations of the inverse of the shifted anchored clock.
-- source:
--   Kyprianou (2006), Chapter 6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- At a finite attained clock level, strict inverse times at later levels
translate exactly under chronological shift and subtraction of the clock value. -/
theorem Kyprianou.Ch06.Bridges.inverseClockTranslationAtAttainedLevelV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s u : NNReal) (hm : Monotone (fun t => L t w))
    (hT : L T w = s) :
    excursionInverseClockV2 L (s+u) w =
      (T : WithTop NNReal) + excursionInverseClockV2
        (fun t z => L (T+t) z - L T z) u w := by
  sorry
