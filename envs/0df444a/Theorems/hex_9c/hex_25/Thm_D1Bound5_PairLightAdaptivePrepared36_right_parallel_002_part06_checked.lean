-- Prove2me | Theorems.hex_9c.hex_25.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_002_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared36.right_parallel_002_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:25:16.763468+00:00
-- url     : https://prove2.me/theorems/9c25544f-ba8f-4691-b2a2-c10c8ba05224
-- title:
--   Selected-floor prefix certificate for prepared pair 36, right list, part 6
-- statement:
--   For prepared pair 36, right list, part 6, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared36.sieve`. Original heads 239 through 250, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight36_002Part06.lean, lines 10-14, SHA-256 929697cdabe4fc186d92e03c10ac1216dbc456894d2c3be6216c2ac9ca20baeb. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_13.hex_c7.Def_D1Bound5_SmallPairLightData36RightRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared36.right_parallel_002_part06_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 12
      (PairLightPrepared36.rightCached.drop 239) (PairLightPrepared36.rightRows.drop 239) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared36
end
