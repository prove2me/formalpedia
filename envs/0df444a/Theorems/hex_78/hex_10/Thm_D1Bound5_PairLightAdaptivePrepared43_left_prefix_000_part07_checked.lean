-- Prove2me | Theorems.hex_78.hex_10.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_000_part07_checked
-- name    : D1Bound5.PairLightAdaptivePrepared43.left_prefix_000_part07_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:17:42.988987+00:00
-- url     : https://prove2.me/theorems/781036d0-d1af-4bf8-b6dc-95673af39be9
-- title:
--   Selected-floor prefix certificate for prepared pair 43, left list, part 7
-- statement:
--   For prepared pair 43, left list, part 7, the selected-floor certificate succeeds for at most `7` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 3, and the sieve is `PairLightPrepared43.sieve`. Original heads 84 through 90, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft43_000Part07.lean, lines 8-13, SHA-256 ff4ece96db9854f99d4296c1664d28b856c3244173e60ee7d2013955d0f5216d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
import Definitions.hex_15.hex_e1.Def_D1Bound5_SmallPairLightData43Left_Definitions_003

section
namespace D1Bound5.PairLightAdaptivePrepared43
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared43.left_prefix_000_part07_checked :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 7
      (PairLightPrepared43.leftCached.drop 84)
      (PairLightPrepared43.leftRows.drop 84) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared43
end
