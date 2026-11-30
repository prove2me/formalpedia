-- Prove2me | Theorems.hex_cb.hex_7d.Thm_D1Bound5_PairLightAdaptivePrepared8_left_prefix_004_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared8.left_prefix_004_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:17:50.688544+00:00
-- url     : https://prove2.me/theorems/cb7d9bd9-3ad3-4ec5-a069-4e4f480b6373
-- title:
--   Selected-floor prefix certificate for prepared pair 8, left list, part 2
-- statement:
--   For prepared pair 8, left list, part 2, the selected-floor certificate succeeds for at most `17` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared8.sieve`. Original heads 305 through 321, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft8_004Part02.lean, lines 11-16, SHA-256 f9d4fc62ea0e3640f1e893895058a6a2e61436c2b90871a6ff24867156f2c42c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_76.Def_D1Bound5_SmallPairLightData8LeftCached_Definitions
import Definitions.hex_87.hex_f6.Def_D1Bound5_SmallPairLightData8LeftRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared8.left_prefix_004_part02_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 17
      (PairLightPrepared8.leftCached.drop 305)
      (PairLightPrepared8.leftRows.drop 305) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared8
end
