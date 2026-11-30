-- Prove2me | Theorems.hex_a7.hex_8a.Thm_D1Bound5_PairLightAdaptivePrepared43_left_prefix_002_part05_checked
-- name    : D1Bound5.PairLightAdaptivePrepared43.left_prefix_002_part05_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:04:41.104983+00:00
-- url     : https://prove2.me/theorems/a78a7e66-0ef0-4c72-8910-af6ac3a0d39e
-- title:
--   Selected-floor prefix certificate for prepared pair 43, left list, part 5
-- statement:
--   For prepared pair 43, left list, part 5, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 3, and the sieve is `PairLightPrepared43.sieve`. Original heads 332 through 355, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft43_002Part05.lean, lines 8-13, SHA-256 92c6d5edab9717157cce74ebb06ab2dd78795b3687265a55df8818f754cea42c. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared43.left_prefix_002_part05_checked :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 24
      (PairLightPrepared43.leftCached.drop 332)
      (PairLightPrepared43.leftRows.drop 332) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared43
end
