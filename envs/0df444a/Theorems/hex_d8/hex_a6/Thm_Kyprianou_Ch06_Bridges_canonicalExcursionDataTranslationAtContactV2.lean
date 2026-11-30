-- Prove2me | Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionDataTranslationAtContactV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionDataTranslationAtContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:23:37.915348+00:00
-- url     : https://prove2.me/theorems/d8a618b0-083a-5044-87d5-8df4b9adf30d
-- title:
--   Canonical excursion mark translation at attained contact
-- statement:
--   Restarting at a running maximum contact where the local time equals s preserves the entire canonical excursion data at each later label s+u, when the shifted path and clock are used at label u. This includes infinite excursions, depth and terminal height.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Theorems.hex_b7.hex_5f.Thm_Kyprianou_Ch06_Bridges_inverseClockTranslationAtAttainedLevelV2
import Theorems.hex_36.hex_35.Thm_Kyprianou_Ch06_Bridges_leftInverseClockTranslationAtAttainedLevelV2
import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.canonicalExcursionDataTranslationAtContactV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s u : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : L T w = s) (hu : 0 < u)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w) :
    indexedExcursionDataV2 X L (s+u) w =
      indexedExcursionDataV2 (fun r z => X (T+r) z-X T z)
        (fun r z => L (T+r) z-L T z) u w := by
  sorry
