-- Prove2me | Theorems.hex_5e.hex_86.Thm_D1Bound5_PairLightAdaptivePrepared10_left_prefix_003_part03_checked
-- name    : D1Bound5.PairLightAdaptivePrepared10.left_prefix_003_part03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:10:15.491794+00:00
-- url     : https://prove2.me/theorems/5e86f038-711a-4402-b2c3-ca599a1fcd93
-- title:
--   Selected-floor prefix certificate for prepared pair 10, left list, part 3
-- statement:
--   For prepared pair 10, left list, part 3, the selected-floor certificate succeeds for at most `25` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared10.sieve`. Original heads 319 through 343, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft10_003Part03.lean, lines 11-16, SHA-256 69c2b8b74133c96cfe8c0c8110a4f94d9e65c3b05ecfaa4eb77fa997faf31ee9. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a5.hex_2b.Def_D1Bound5_SmallPairLightData10LeftCached_Definitions
import Definitions.hex_0d.hex_14.Def_D1Bound5_SmallPairLightData10LeftRows_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared10.left_prefix_003_part03_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 25
      (PairLightPrepared10.leftCached.drop 319)
      (PairLightPrepared10.leftRows.drop 319) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared10
end
