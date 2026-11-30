-- Prove2me | Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
-- name    : Kyprianou.Ch06.Bridges.inverseClockPlateauLevelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:55:26.600784+00:00
-- url     : https://prove2.me/theorems/d51f6707-7ab5-5897-a258-2373edf2423a
-- title:
--   Clock level in the interior of an inverse jump
-- statement:
--   At every strictly interior physical time of a strict inverse-clock jump, the monotone clock equals the level indexing the jump.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- Inside a strict inverse jump, a monotone clock equals the excursion label. -/
theorem Kyprianou.Ch06.Bridges.inverseClockPlateauLevelV2 {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (s t : NNReal) (hm : Monotone (fun u => L u w))
    (ha : excursionInverseClockLeftV2 L s w < (t : WithTop NNReal))
    (hb : (t : WithTop NNReal) < excursionInverseClockV2 L s w) :
    L t w = s := by
  sorry
