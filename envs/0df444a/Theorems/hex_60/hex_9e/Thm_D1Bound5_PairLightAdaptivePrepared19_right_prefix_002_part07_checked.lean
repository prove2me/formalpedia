-- Prove2me | Theorems.hex_60.hex_9e.Thm_D1Bound5_PairLightAdaptivePrepared19_right_prefix_002_part07_checked
-- name    : D1Bound5.PairLightAdaptivePrepared19.right_prefix_002_part07_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:03:02.84273+00:00
-- url     : https://prove2.me/theorems/609e0bd8-a983-48a6-9595-673f3c6d411a
-- title:
--   Selected-floor prefix certificate for prepared pair 19, right list, part 7
-- statement:
--   For prepared pair 19, right list, part 7, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared19.sieve`. Original heads 416 through 439, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight19_002Part07.lean, lines 11-16, SHA-256 07c2a01825c01be44136cc7d9c1926f49cda9f046ef60a0bc5d63609eb5872a0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_a6.hex_f1.Def_D1Bound5_SmallPairLightData19RightRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared19.right_prefix_002_part07_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 24
      (PairLightPrepared19.rightCached.drop 416)
      (PairLightPrepared19.rightRows.drop 416) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared19
end
