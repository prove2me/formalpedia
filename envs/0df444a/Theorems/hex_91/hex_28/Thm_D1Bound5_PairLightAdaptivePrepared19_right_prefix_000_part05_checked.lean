-- Prove2me | Theorems.hex_91.hex_28.Thm_D1Bound5_PairLightAdaptivePrepared19_right_prefix_000_part05_checked
-- name    : D1Bound5.PairLightAdaptivePrepared19.right_prefix_000_part05_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:02:18.968994+00:00
-- url     : https://prove2.me/theorems/9128233f-3dcb-4e2d-a3bc-0d6e65059ae5
-- title:
--   Selected-floor prefix certificate for prepared pair 19, right list, part 5
-- statement:
--   For prepared pair 19, right list, part 5, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared19.sieve`. Original heads 60 through 71, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight19_000Part05.lean, lines 11-16, SHA-256 ad34185e7889e05d37b68c362c36b1026fa2b311af114297308a27de8b6c5bdc. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_a6.hex_f1.Def_D1Bound5_SmallPairLightData19RightRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared19.right_prefix_000_part05_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 12
      (PairLightPrepared19.rightCached.drop 60)
      (PairLightPrepared19.rightRows.drop 60) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared19
end
