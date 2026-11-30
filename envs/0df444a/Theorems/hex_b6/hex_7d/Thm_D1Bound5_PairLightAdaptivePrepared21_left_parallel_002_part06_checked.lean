-- Prove2me | Theorems.hex_b6.hex_7d.Thm_D1Bound5_PairLightAdaptivePrepared21_left_parallel_002_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared21.left_parallel_002_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:28:00.981048+00:00
-- url     : https://prove2.me/theorems/b67d6ce6-f937-44ef-8cc0-23197aa843ad
-- title:
--   Selected-floor prefix certificate for prepared pair 21, left list, part 6
-- statement:
--   For prepared pair 21, left list, part 6, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared21.sieve`. Original heads 256 through 267, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft21_002Part06.lean, lines 10-14, SHA-256 4088748ebe7c27617dedc0a4b234a0c8e3833a2aa7ce69bc51eb1938488b4bf2. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightAdaptivePrepared21.left_parallel_002_part06_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 12
      (PairLightPrepared21.leftCached.drop 256) (PairLightPrepared21.leftRows.drop 256) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared21
end
