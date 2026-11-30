-- Prove2me | Theorems.hex_62.hex_9a.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_006_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_006_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:04:08.092799+00:00
-- url     : https://prove2.me/theorems/629a7ee2-e408-4e96-81af-9c3af0d6faf4
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 1
-- statement:
--   For prepared pair 26, right list, part 1, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 455 through 466; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_006Part01.lean, lines 7-11, SHA-256 90e2f8991361148b6491c43d1e0ed02afece850bf6f6df8b81d2a1badae6e703. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_006_part01_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (rightCached006.drop 12) (rightRows006.drop 12) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
