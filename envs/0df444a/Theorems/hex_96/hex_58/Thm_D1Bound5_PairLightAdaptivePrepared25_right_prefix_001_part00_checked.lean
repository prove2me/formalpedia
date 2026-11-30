-- Prove2me | Theorems.hex_96.hex_58.Thm_D1Bound5_PairLightAdaptivePrepared25_right_prefix_001_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared25.right_prefix_001_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:07:02.30256+00:00
-- url     : https://prove2.me/theorems/965851e9-a006-4658-b9c6-259ec86d95ac
-- title:
--   Selected-floor prefix certificate for prepared pair 25, right list, part 0
-- statement:
--   For prepared pair 25, right list, part 0, the selected-floor certificate succeeds for at most `38` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared25.sieve`. Original heads 125 through 162, each compared with its entire remaining tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight25_001Part00.lean, lines 7-11, SHA-256 a6d451b6b427eedd3ca99bd870d82e90882f4937808c9103ccbd253ead4bca06. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d3.hex_81.Def_D1Bound5_SmallPairLightAdaptiveData25_Definitions
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared25
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared25.right_prefix_001_part00_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared25.sieve 38
      (rightCached001.drop 0) (rightRows001.drop 0) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared25
end
