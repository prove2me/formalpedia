-- Prove2me | Theorems.hex_5a.hex_2f.Thm_D1Bound5_PairLightAdaptivePrepared21_left_parallel_003_part04_checked
-- name    : D1Bound5.PairLightAdaptivePrepared21.left_parallel_003_part04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:26:49.261458+00:00
-- url     : https://prove2.me/theorems/5a2fe6e4-9508-45b9-a6d1-2e4b3c3db7e1
-- title:
--   Selected-floor prefix certificate for prepared pair 21, left list, part 4
-- statement:
--   For prepared pair 21, left list, part 4, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared21.sieve`. Original heads 383 through 394, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft21_003Part04.lean, lines 10-14, SHA-256 f97a0d4dbb5882409827aa3797347c18d6fa9e25a798b876cec290f22bb39044. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0f.hex_83.Def_D1Bound5_SmallPairLightData21LeftCached_Definitions
import Definitions.hex_e3.hex_96.Def_D1Bound5_SmallPairLightData21LeftRows_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared21.left_parallel_003_part04_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 12
      (PairLightPrepared21.leftCached.drop 383) (PairLightPrepared21.leftRows.drop 383) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared21
end
