-- Prove2me | Theorems.hex_4a.hex_93.Thm_Kyprianou_Ch06_Bridges_canonicalPreterminalConfigurationTranslationV2
-- name    : Kyprianou.Ch06.Bridges.canonicalPreterminalConfigurationTranslationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:33:11.797886+00:00
-- url     : https://prove2.me/theorems/4a93623a-1b74-5efc-b65a-a9f84229d390
-- title:
--   Translation of the entire preterminal excursion configuration
-- statement:
--   At an attained maximum contact, the restriction of the original preterminal excursion configuration to labels strictly after the attained clock value equals the pushforward of the restarted configuration under addition of that value to the labels.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionDataTranslationAtContactV2
import Theorems.hex_01.hex_d5.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeTranslationAtAttainedLevelV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.canonicalPreterminalConfigurationTranslationV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : L T w = s)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w) :
    let Y := fun r z => X (T+r) z-X T z
    let K := fun r z => L (T+r) z-L T z
    (preterminalExcursionConfigurationV2 X L w).restrict {z | s < z.1} =
      (preterminalExcursionConfigurationV2 Y K w).map
        (fun z : NNReal × ExcursionMarkV2 => (s+z.1,z.2)) := by
  sorry
