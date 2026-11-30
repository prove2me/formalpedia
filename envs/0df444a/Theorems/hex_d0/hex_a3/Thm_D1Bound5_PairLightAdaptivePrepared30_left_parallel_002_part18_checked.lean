-- Prove2me | Theorems.hex_d0.hex_a3.Thm_D1Bound5_PairLightAdaptivePrepared30_left_parallel_002_part18_checked
-- name    : D1Bound5.PairLightAdaptivePrepared30.left_parallel_002_part18_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:14:59.719233+00:00
-- url     : https://prove2.me/theorems/d0a39a83-90f2-45cb-a95a-aeedc89521cf
-- title:
--   Selected-floor prefix certificate for prepared pair 30, left list, part 18
-- statement:
--   For prepared pair 30, left list, part 18, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared30.sieve`. Original heads 428 through 439, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft30_002Part18.lean, lines 10-14, SHA-256 27cdfecbef946ff3433e23908864c6eebbff6746b51b94ab87b024354f28ba4a. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d1.hex_2f.Def_D1Bound5_SmallPairLightData30LeftCached_Definitions
import Definitions.hex_ce.hex_e6.Def_D1Bound5_SmallPairLightData30LeftRows_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared30
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared30.left_parallel_002_part18_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 12
      (PairLightPrepared30.leftCached.drop 428) (PairLightPrepared30.leftRows.drop 428) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared30
end
