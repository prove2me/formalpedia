-- Prove2me | Theorems.hex_b0.hex_2e.Thm_D1Bound5_PairLightAdaptivePrepared24_left_prefix_000_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared24.left_prefix_000_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:02:30.93118+00:00
-- url     : https://prove2.me/theorems/b02e785a-73b9-46d8-8879-12dedb881a30
-- title:
--   Selected-floor prefix certificate for prepared pair 24, left list, part 1
-- statement:
--   For prepared pair 24, left list, part 1, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared24.sieve`. Original heads 12 through 23, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft24_000Part01.lean, lines 11-16, SHA-256 de1da279adb6c43ffdf8f026897edfe4141202be7d7af1b0f18af54b8c634f76. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
import Definitions.hex_f5.hex_d4.Def_D1Bound5_SmallPairLightData24LeftRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared24
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared24.left_prefix_000_part01_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 12
      (PairLightPrepared24.leftCached.drop 12)
      (PairLightPrepared24.leftRows.drop 12) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared24
end
