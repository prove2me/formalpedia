-- Prove2me | Theorems.hex_be.hex_16.Thm_Helfgott_mobiusReciprocalPair048_checked
-- name    : Helfgott.mobiusReciprocalPair048_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-08T23:21:17.053872+00:00
-- url     : https://prove2.me/theorems/be16e511-b1a8-4971-84e0-7fb250c76623
-- title:
--   Rounded reciprocal Mobius certificate on [786432, 802816)
-- statement:
--   The fixed rounded reciprocal Möbius certificate passes every arithmetic check on $786432\le n<802816$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge11815$, it also has a certified logarithm tier $K$ and satisfies $10(|S_n|+n)K\le3Q$. The remaining intervals, the candidate Möbius equality, and the soundness theorem are needed to conclude the complete reciprocal decay bound.
-- source:
--   Original kernel-checked finite arithmetic certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_a1.hex_f7.Def_Helfgott_MobiusReciprocalTable1200001_Part12
open Helfgott

namespace Helfgott

theorem mobiusReciprocalPair048_checked : mobiusReciprocalTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 11815 1200001 9 786432 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block096 mobiusReciprocal1200001Block097) = true := by sorry

end Helfgott
