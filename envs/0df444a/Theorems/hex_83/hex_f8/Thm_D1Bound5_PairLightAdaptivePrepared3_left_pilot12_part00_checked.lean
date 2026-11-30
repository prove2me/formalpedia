-- Prove2me | Theorems.hex_83.hex_f8.Thm_D1Bound5_PairLightAdaptivePrepared3_left_pilot12_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared3.left_pilot12_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:06:17.61765+00:00
-- url     : https://prove2.me/theorems/83f85070-483b-4dec-a9e3-b30ecacd4966
-- title:
--   Selected-floor prefix certificate for prepared pair 3, left list, part 0
-- statement:
--   For prepared pair 3, left list, part 0, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared3.sieve`. Original heads 0 through 11, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft3_Pilot12Part00.lean, lines 9-14, SHA-256 f0fa3302964f4fbd55c5b2dfdf88000cc1fe3a4f188f27507831d53b2619ca3d. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_36.hex_37.Def_D1Bound5_SmallPairLightData3LeftRows_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_56.hex_8f.Def_D1Bound5_SmallPairLightData3Left_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared3
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared3.left_pilot12_part00_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 12
      (PairLightPrepared3.leftCached.drop 0)
      (PairLightPrepared3.leftRows.drop 0) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared3
end
