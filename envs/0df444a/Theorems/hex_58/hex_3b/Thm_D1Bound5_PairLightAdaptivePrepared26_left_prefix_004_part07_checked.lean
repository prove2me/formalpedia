-- Prove2me | Theorems.hex_58.hex_3b.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_004_part07_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.left_prefix_004_part07_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:07:18.511381+00:00
-- url     : https://prove2.me/theorems/583b9b0c-0e97-40cd-8b6e-36c29af98a71
-- title:
--   Selected-floor prefix certificate for prepared pair 26, left list, part 7
-- statement:
--   For prepared pair 26, left list, part 7, the selected-floor certificate succeeds for at most `1` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 335 through 335; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft26_004Part07.lean, lines 7-11, SHA-256 a7dd543c34e491bbb01b50399d35e0fb6a616a400dc826227b8d28549d1d0176. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.left_prefix_004_part07_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 1
      (leftCached004.drop 84) (leftRows004.drop 84) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
