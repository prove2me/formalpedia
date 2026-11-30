-- Prove2me | Theorems.hex_97.hex_15.Thm_D1Bound5_PairLightAdaptivePrepared14_left_parallel_001_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared14.left_parallel_001_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:02:32.263979+00:00
-- url     : https://prove2.me/theorems/9715d36b-1e09-43fa-8f97-7dc0ce555142
-- title:
--   Selected-floor prefix certificate for prepared pair 14, left list, part 0
-- statement:
--   For prepared pair 14, left list, part 0, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 2, and the sieve is `PairLightPrepared14.sieve`. Original heads 88 through 99, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft14_001Part00.lean, lines 10-14, SHA-256 379881e49058359704b261584089d8542c799a5b02c2dc47903c09fb58f29c7e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_54.hex_30.Def_D1Bound5_SmallPairLightData14LeftRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared14.left_parallel_001_part00_checked :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.leftCached.drop 88) (PairLightPrepared14.leftRows.drop 88) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared14
end
