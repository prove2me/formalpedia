-- Prove2me | Theorems.hex_bd.hex_82.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_001_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_001_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:59:54.070638+00:00
-- url     : https://prove2.me/theorems/bd828e70-370f-4e7a-84f1-2deee6af39d8
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 2
-- statement:
--   For prepared pair 26, right list, part 2, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 60 through 62; all later vertices retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_001Part02.lean, lines 7-11, SHA-256 7fba2e26a4cff377ecfbf54a11a6f6b884b0f082d2d5ccd4f852da6741a5283a. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_001_part02_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached001.drop 6) (rightRows001.drop 6) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
