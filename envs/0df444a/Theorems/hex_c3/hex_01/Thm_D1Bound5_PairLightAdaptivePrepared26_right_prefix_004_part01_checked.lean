-- Prove2me | Theorems.hex_c3.hex_01.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_004_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_004_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:04:55.915978+00:00
-- url     : https://prove2.me/theorems/c3010146-b3e9-4be7-a80a-7dc7f44a26cb
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 1
-- statement:
--   For prepared pair 26, right list, part 1, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 263 through 274; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_004Part01.lean, lines 7-11, SHA-256 96ea25fa5010f5a834356a1c3b8d1fb06dfa21a16db297033dce617e241ca427. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_004_part01_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (rightCached004.drop 12) (rightRows004.drop 12) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
