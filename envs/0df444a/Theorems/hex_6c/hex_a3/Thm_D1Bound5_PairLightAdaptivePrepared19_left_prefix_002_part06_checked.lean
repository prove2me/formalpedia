-- Prove2me | Theorems.hex_6c.hex_a3.Thm_D1Bound5_PairLightAdaptivePrepared19_left_prefix_002_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared19.left_prefix_002_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:22:36.743755+00:00
-- url     : https://prove2.me/theorems/6ca36bd0-a450-41d8-bba1-36d5ed605f8e
-- title:
--   Selected-floor prefix certificate for prepared pair 19, left list, part 6
-- statement:
--   For prepared pair 19, left list, part 6, the selected-floor certificate succeeds for at most `24` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared19.sieve`. Original heads 392 through 415, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft19_002Part06.lean, lines 11-16, SHA-256 a3a9cc881a6488f7c782b84a24bbe3c7eedb36f9567416fbc6d75842f7e79307. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_02.hex_e7.Def_D1Bound5_SmallPairLightData19LeftCached_Definitions
import Definitions.hex_c9.hex_d5.Def_D1Bound5_SmallPairLightData19LeftRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared19.left_prefix_002_part06_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 24
      (PairLightPrepared19.leftCached.drop 392)
      (PairLightPrepared19.leftRows.drop 392) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared19
end
