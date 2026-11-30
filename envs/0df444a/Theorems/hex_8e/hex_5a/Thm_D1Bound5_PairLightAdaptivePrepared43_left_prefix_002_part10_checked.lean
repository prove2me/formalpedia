-- Prove2me | Theorems.hex_8e.hex_5a.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_002_part10_checked
-- name    : D1Bound5.PairLightAdaptivePrepared43.left_prefix_002_part10_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:04:41.123819+00:00
-- url     : https://prove2.me/theorems/8e5aefe1-ae07-47e7-a621-a5a7c4198f31
-- title:
--   Selected-floor prefix certificate for prepared pair 43, left list, part 10
-- statement:
--   For prepared pair 43, left list, part 10, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 3, and the sieve is `PairLightPrepared43.sieve`. Original heads 452 through 475, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft43_002Part10.lean, lines 8-13, SHA-256 bf308f8bfdfc5d3dadd4e7985bb9192d37a37e079cc3b6a0f0ed95e9125129e7. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared43.left_prefix_002_part10_checked :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 24
      (PairLightPrepared43.leftCached.drop 452)
      (PairLightPrepared43.leftRows.drop 452) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared43
end
