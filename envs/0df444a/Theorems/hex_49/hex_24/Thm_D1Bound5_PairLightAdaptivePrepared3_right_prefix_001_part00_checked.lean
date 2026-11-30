-- Prove2me | Theorems.hex_49.hex_24.Thm_D1Bound5_PairLightAdaptivePrepared3_right_prefix_001_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared3.right_prefix_001_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:05:44.533557+00:00
-- url     : https://prove2.me/theorems/4924d380-7ef7-44e7-aa65-1c5b80fb8fa6
-- title:
--   Selected-floor prefix certificate for prepared pair 3, right list, part 0
-- statement:
--   For prepared pair 3, right list, part 0, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared3.sieve`. Original heads 111 through 134, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight3_001Part00.lean, lines 10-15, SHA-256 cc2f96dc2477dba84fb509750c85497d97b3907a0eeda1e544611138b9684a1a. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared3.right_prefix_001_part00_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared3.sieve 24
      (PairLightPrepared3.rightCached.drop 111)
      (PairLightPrepared3.rightRows.drop 111) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared3
end
