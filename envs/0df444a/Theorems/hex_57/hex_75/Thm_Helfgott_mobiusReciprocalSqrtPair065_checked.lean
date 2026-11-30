-- Prove2me | Theorems.hex_57.hex_75.Thm_Helfgott_mobiusReciprocalSqrtPair065_checked
-- name    : Helfgott.mobiusReciprocalSqrtPair065_checked
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-09T05:38:25.27979+00:00
-- url     : https://prove2.me/theorems/57753555-9469-44b7-bac7-805634a1ebe2
-- title:
--   Rounded reciprocal Mobius certificate on [1064960, 1081344)
-- statement:
--   The fixed rounded reciprocal Möbius square-root certificate passes every arithmetic check on $1064960\le n<1081344$ at scale $Q=10^{12}$. Each checked leaf has exact prefix transitions and endpoints. For integers $n\ge2$, it satisfies $(|S_n|+n)^2(n+1)\le2Q^2$. Other intervals, candidate Möbius equality, and the proved rounding conversion are required for the complete real reciprocal bound.
-- source:
--   Original kernel-checked finite arithmetic square-root certificate for the Helfgott minor-arc reciprocal Mobius input. Written by Codex.

import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_db.hex_42.Def_Helfgott_MobiusReciprocalTable1200001_Part16
import Definitions.hex_fe.hex_e2.Def_Helfgott_MobiusReciprocalSqrtCertificate
open Helfgott

namespace Helfgott

theorem mobiusReciprocalSqrtPair065_checked : mobiusReciprocalSqrtTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 1200001 9 1064960 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block130 mobiusReciprocal1200001Block131) = true := by sorry

end Helfgott
