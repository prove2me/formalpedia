-- Prove2me | Theorems.hex_94.hex_08.Thm_D1Bound5_PairLightAdaptivePrepared3_right_prefix_001_part03_checked
-- name    : D1Bound5.PairLightAdaptivePrepared3.right_prefix_001_part03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:17:41.383226+00:00
-- url     : https://prove2.me/theorems/9408963a-d6aa-46c0-a14f-ad90100aed89
-- title:
--   Selected-floor prefix certificate for prepared pair 3, right list, part 3
-- statement:
--   For prepared pair 3, right list, part 3, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared3.sieve`. Original heads 183 through 206, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight3_001Part03.lean, lines 10-15, SHA-256 9361ed31ff6f8f063e95b18188956a04ab41287e23f8f5212682b2cf4b8da045. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_3a.hex_2f.Def_D1Bound5_SmallPairLightData3RightCached_Definitions
import Definitions.hex_88.hex_6d.Def_D1Bound5_SmallPairLightData3RightRows_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared3
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared3.right_prefix_001_part03_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 24
      (PairLightPrepared3.rightCached.drop 183)
      (PairLightPrepared3.rightRows.drop 183) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared3
end
