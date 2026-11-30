-- Prove2me | Theorems.hex_51.hex_5f.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_006_part13_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.left_prefix_006_part13_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:25:05.008819+00:00
-- url     : https://prove2.me/theorems/515f100e-8665-43df-8d38-13c820e4ae24
-- title:
--   Selected-floor prefix certificate for prepared pair 26, left list, part 13
-- statement:
--   For prepared pair 26, left list, part 13, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Original heads 599 through 610; every full later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft26_006Part13.lean, lines 7-11, SHA-256 441d926832ed48f59f79bb162bb7d5f0cac3f54b5eafd63f9d228eaea24bd610. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.left_prefix_006_part13_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 12
      (leftCached006.drop 156) (leftRows006.drop 156) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
