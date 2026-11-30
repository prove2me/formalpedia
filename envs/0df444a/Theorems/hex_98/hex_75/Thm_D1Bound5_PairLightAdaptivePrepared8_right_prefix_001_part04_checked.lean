-- Prove2me | Theorems.hex_98.hex_75.Thm_D1Bound5_PairLightAdaptivePrepared8_right_prefix_001_part04_checked
-- name    : D1Bound5.PairLightAdaptivePrepared8.right_prefix_001_part04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:29:16.697515+00:00
-- url     : https://prove2.me/theorems/9875dd1d-c897-4cd4-9d8f-bab79ad34a1e
-- title:
--   Selected-floor prefix certificate for prepared pair 8, right list, part 4
-- statement:
--   For prepared pair 8, right list, part 4, the selected-floor certificate succeeds for at most `11` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared8.sieve`. Original heads 99 through 109, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight8_001Part04.lean, lines 11-16, SHA-256 d48933aa03612437be1f8413f7b8ab2713232f8752252764d6091e0cc40d1cea. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0d.hex_69.Def_D1Bound5_SmallPairLightData8RightCached_Definitions
import Definitions.hex_28.hex_4c.Def_D1Bound5_SmallPairLightData8RightRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared8.right_prefix_001_part04_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 11
      (PairLightPrepared8.rightCached.drop 99)
      (PairLightPrepared8.rightRows.drop 99) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared8
end
