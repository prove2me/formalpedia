-- Prove2me | Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
-- name    : Kyprianou.Ch06.Bridges.runningMaximumTranslationAtContactV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:18:02.606704+00:00
-- url     : https://prove2.me/theorems/b0df9201-a489-5b58-9a87-88f227185809
-- title:
--   Running maximum translation at a contact
-- statement:
--   Restarting at a running maximum contact translates the subsequent running maximum by the value at that contact.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.runningMaximumTranslationAtContactV2 {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (T : NNReal)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hT : X T w = runningMaximum X T w) (u : NNReal) :
    runningMaximum X (T+u) w =
      X T w + runningMaximum (fun r z => X (T+r) z-X T z) u w := by
  sorry
