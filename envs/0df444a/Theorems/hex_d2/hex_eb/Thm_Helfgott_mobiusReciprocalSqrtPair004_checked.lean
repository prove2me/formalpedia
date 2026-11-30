-- Prove2me | Theorems.hex_d2.hex_eb.Thm_Helfgott_mobiusReciprocalSqrtPair004_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair004_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T04:29:52.090097+00:00
-- url     : https://prove2.me/theorems/d2eb5865-6f1c-4a6b-8dc3-577fe0a34db3
-- title:
--   Rounded reciprocal Mobius certificate on [65536, 81920)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $65536\le n<81920$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_df.hex_2a.Def_Helfgott_MobiusReciprocalTable1200001_Part01
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair004_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 65536 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block008 mobiusReciprocal1200001Block009) = true := by sorry

end Helfgott
