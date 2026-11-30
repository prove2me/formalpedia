-- Prove2me | Theorems.hex_58.hex_3e.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_005_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.left_prefix_005_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:58:24.354535+00:00
-- url     : https://prove2.me/theorems/583e6eba-77e8-4f19-b563-aff649f5847d
-- title:
--   Selected-floor prefix certificate for prepared pair 26, left list, part 6
-- statement:
--   For prepared pair 26, left list, part 6, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 408 through 419; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft26_005Part06.lean, lines 7-11, SHA-256 9c094e88234a550d74ac4bda5427a3e6ec2a317bf8c42107b2fd38e15f03dcf7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.left_prefix_005_part06_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (leftCached005.drop 72) (leftRows005.drop 72) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
