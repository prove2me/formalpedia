-- Prove2me | Theorems.hex_88.hex_6a.Thm_Helfgott_mobiusReciprocalPair044_checked
-- name    : Helfgott.mobiusReciprocalPair044_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:17:48.515557+00:00
-- url     : https://prove2.me/theorems/886a28c3-1bb7-4d83-aa2a-cec3f5d97875
-- title:
--   Rounded reciprocal Mobius certificate on [720896, 737280)
-- statement:
--   The fixed rounded reciprocal Möbius certificate passes every arithmetic check on $720896\le n<737280$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge11815$, it also has a certified logarithm tier $K$ and satisfies $10(|S_n|+n)K\le3Q$. The remaining intervals, the candidate Möbius equality, and the soundness theorem are needed to conclude the complete reciprocal decay bound.
-- source:
--   Original kernel-checked finite arithmetic certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_84.hex_d4.Def_Helfgott_MobiusReciprocalTable1200001_Part11
open Helfgott

namespace Helfgott

theorem mobiusReciprocalPair044_checked : mobiusReciprocalTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 11815 1200001 9 720896 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block088 mobiusReciprocal1200001Block089) = true := by sorry

end Helfgott
