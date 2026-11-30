-- Prove2me | Theorems.hex_d4.hex_5f.Thm_D1Bound5_PairLightAdaptivePrepared10_left_prefix_004_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared10.left_prefix_004_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:03:00.698744+00:00
-- url     : https://prove2.me/theorems/d45fb727-1fee-44f8-b785-3225483da497
-- title:
--   Selected-floor prefix certificate for prepared pair 10, left list, part 0
-- statement:
--   For prepared pair 10, left list, part 0, the selected-floor certificate succeeds for at most `36` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared10.sieve`. Original heads 405 through 440, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft10_004Part00.lean, lines 11-16, SHA-256 278915af41af031acf19e4d0b118926d8de9dc7c83b625e3b27392ba6d377cd7. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared10.left_prefix_004_part00_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 36
      (PairLightPrepared10.leftCached.drop 405)
      (PairLightPrepared10.leftRows.drop 405) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared10
end
