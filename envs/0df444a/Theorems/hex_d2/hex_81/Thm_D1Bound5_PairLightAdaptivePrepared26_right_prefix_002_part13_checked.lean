-- Prove2me | Theorems.hex_d2.hex_81.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_002_part13_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_002_part13_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:09:51.639173+00:00
-- url     : https://prove2.me/theorems/d281a600-d520-40c4-ae98-112e6e7dc00f
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 13
-- statement:
--   For prepared pair 26, right list, part 13, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 152 through 154; all later vertices retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_002Part13.lean, lines 7-11, SHA-256 ae4f78aeb1f9fa2f8bc0eef60d47abf15703a7f99d80360079ee3b9295797d0e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_002_part13_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached002.drop 39) (rightRows002.drop 39) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
