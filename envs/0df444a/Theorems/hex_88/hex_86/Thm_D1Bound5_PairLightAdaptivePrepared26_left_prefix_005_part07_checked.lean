-- Prove2me | Theorems.hex_88.hex_86.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_005_part07_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.left_prefix_005_part07_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:05:43.323069+00:00
-- url     : https://prove2.me/theorems/8886ab33-0a37-4662-9746-82067ad20459
-- title:
--   Selected-floor prefix certificate for prepared pair 26, left list, part 7
-- statement:
--   For prepared pair 26, left list, part 7, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 420 through 431; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft26_005Part07.lean, lines 7-11, SHA-256 2c889fad21d20c9374df30ec93d21b70f2e4ce931f6ef3ff4f03520bf0b4a7e8. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.left_prefix_005_part07_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (leftCached005.drop 84) (leftRows005.drop 84) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
