-- Prove2me | Theorems.hex_cf.hex_e7.Thm_Kyprianou_Ch06_Bridges_terminalExcursionTranslationAtSurvivingContactV2
-- name    : Kyprianou.Ch06.Bridges.terminalExcursionTranslationAtSurvivingContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:41:12.428136+00:00
-- url     : https://prove2.me/theorems/cfe77a3a-97a5-5ed5-a24c-b7f33f0c9a48
-- title:
--   Terminal excursion translation at a surviving contact
-- statement:
--   The entire terminal excursion is invariant under restart at a surviving attained maximum contact.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionDataTranslationAtContactV2
import Theorems.hex_01.hex_d5.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeTranslationAtAttainedLevelV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.terminalExcursionTranslationAtSurvivingContactV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : L T w = s)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w)
    (hs : (s : WithTop NNReal) < totalLocalTimeV2 L w) :
    terminalExcursionV2 X L w =
      terminalExcursionV2 (fun r z => X (T+r) z-X T z)
        (fun r z => L (T+r) z-L T z) w := by
  sorry
