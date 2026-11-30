-- Prove2me | Theorems.hex_c1.hex_e4.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_001_part17_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.left_prefix_001_part17_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:11:23.528457+00:00
-- url     : https://prove2.me/theorems/c1e42a5d-09aa-4a42-9227-6875788281f9
-- title:
--   Selected-floor prefix certificate for prepared pair 26, left list, part 17
-- statement:
--   For prepared pair 26, left list, part 17, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 105 through 107; all later vertices retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft26_001Part17.lean, lines 7-11, SHA-256 fd2ccba2d87fa3326509f60f15cda43df72f9eaaf00d83ac737914ef5df57cf5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.left_prefix_001_part17_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (leftCached001.drop 51) (leftRows001.drop 51) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
