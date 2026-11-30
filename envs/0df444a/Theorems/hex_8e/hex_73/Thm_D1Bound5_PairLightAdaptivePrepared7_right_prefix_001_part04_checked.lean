-- Prove2me | Theorems.hex_8e.hex_73.Thm_D1Bound5_PairLightAdaptivePrepared7_right_prefix_001_part04_checked
-- name    : D1Bound5.PairLightAdaptivePrepared7.right_prefix_001_part04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:01:44.835066+00:00
-- url     : https://prove2.me/theorems/8e739c05-37dc-4c1f-80e6-7ca8723e83ed
-- title:
--   Selected-floor prefix certificate for prepared pair 7, right list, part 4
-- statement:
--   For prepared pair 7, right list, part 4, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared7.sieve`. Original heads 202 through 225, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight7_001Part04.lean, lines 11-16, SHA-256 6bb7f3512d973d37bcd8e30148f90c848ae87f51c0c18c93166c33beda4f35e0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_fd.hex_78.Def_D1Bound5_SmallPairLightData7RightCached_Definitions
import Definitions.hex_d2.hex_2b.Def_D1Bound5_SmallPairLightData7RightRows_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared7
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared7.right_prefix_001_part04_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared7.sieve 24
      (PairLightPrepared7.rightCached.drop 202)
      (PairLightPrepared7.rightRows.drop 202) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared7
end
