-- Prove2me | Theorems.hex_c2.hex_e6.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_005_part03_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_005_part03_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:31:23.786248+00:00
-- url     : https://prove2.me/theorems/c2e64c8d-d3bb-45d4-9546-c73272249e57
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 3
-- statement:
--   For prepared pair 26, right list, part 3, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 372 through 383; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_005Part03.lean, lines 7-11, SHA-256 871e669f92b58afcfebd0c84e1b1272d599c667d10d57a85b11aa8590fad4e61. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_005_part03_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (rightCached005.drop 36) (rightRows005.drop 36) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
