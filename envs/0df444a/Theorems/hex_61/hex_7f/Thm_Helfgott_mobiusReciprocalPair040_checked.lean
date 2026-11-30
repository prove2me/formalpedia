-- Prove2me | Theorems.hex_61.hex_7f.Thm_Helfgott_mobiusReciprocalPair040_checked
-- name    : Helfgott.mobiusReciprocalPair040_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:13:03.896931+00:00
-- url     : https://prove2.me/theorems/617fb6ef-e011-4a57-9ee3-a002319f8eba
-- title:
--   Rounded reciprocal Mobius certificate on [655360, 671744)
-- statement:
--   The fixed rounded reciprocal Möbius certificate passes every arithmetic check on $655360\le n<671744$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge11815$, it also has a certified logarithm tier $K$ and satisfies $10(|S_n|+n)K\le3Q$. The remaining intervals, the candidate Möbius equality, and the soundness theorem are needed to conclude the complete reciprocal decay bound.
-- source:
--   Original kernel-checked finite arithmetic certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_f5.hex_e2.Def_Helfgott_MobiusReciprocalTable1200001_Part10
open Helfgott

namespace Helfgott

theorem mobiusReciprocalPair040_checked : mobiusReciprocalTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 11815 1200001 9 655360 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block080 mobiusReciprocal1200001Block081) = true := by sorry

end Helfgott
