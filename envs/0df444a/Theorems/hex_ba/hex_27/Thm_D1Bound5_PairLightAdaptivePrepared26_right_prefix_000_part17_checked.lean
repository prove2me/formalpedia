-- Prove2me | Theorems.hex_ba.hex_27.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_000_part17_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_000_part17_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:08:22.650623+00:00
-- url     : https://prove2.me/theorems/ba276998-07c4-46d1-9ee7-5e57a3bc451e
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 17
-- statement:
--   For prepared pair 26, right list, part 17, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Heads 51 through 53 of the original first block; every full tail is retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_000Part17.lean, lines 7-11, SHA-256 184a8ddd1d3fac9133fbe73b6635f801c8e51b722cf45ea211ebcc65f4fef298. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_000_part17_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached000.drop 51) (rightRows000.drop 51) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
