-- Prove2me | Theorems.hex_57.hex_f2.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionTailLifeRegularBridgeV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionTailLifeRegularBridgeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:54:27.574612+00:00
-- url     : https://prove2.me/theorems/57f254ff-6821-5859-b31c-29be1929e6e3
-- title:
--   Regular tail-life equals shifted total local time
-- statement:
--   When total local time splits as s plus a shifted total, the regular tail remaining lifetime (total minus s, with infinity retained) equals the shifted total. Pure WithTop algebra isolating the life part of the strict-tail regeneration for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Isolates the already-verified WithTop life algebra (v50 hPhiLifeReg core) using attained-level total translation 01d5f599 as hypothesis; terminal/config/prior/final assembly remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.canonicalExcursionTailLifeRegularBridgeV2
    {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T0 s : NNReal)
    (hTot : totalLocalTimeV2 L w = (s : WithTop NNReal) + totalLocalTimeV2 (fun t z => L (T0 + t) z - L T0 z) w) :
    (if totalLocalTimeV2 L w = ⊤ then (⊤ : WithTop NNReal)
      else ((((totalLocalTimeV2 L w).untopD 0 - s : NNReal)) : WithTop NNReal)) =
      totalLocalTimeV2 (fun t z => L (T0 + t) z - L T0 z) w := by sorry
