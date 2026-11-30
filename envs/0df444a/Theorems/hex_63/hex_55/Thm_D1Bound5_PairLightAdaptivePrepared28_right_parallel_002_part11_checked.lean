-- Prove2me | Theorems.hex_63.hex_55.Thm_D1Bound5_PairLightAdaptivePrepared28_right_parallel_002_part11_checked
-- name    : D1Bound5.PairLightAdaptivePrepared28.right_parallel_002_part11_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:11:25.219042+00:00
-- url     : https://prove2.me/theorems/63557bc0-7824-43fb-abaf-07e02b1713ce
-- title:
--   Selected-floor prefix certificate for prepared pair 28, right list, part 11
-- statement:
--   For prepared pair 28, right list, part 11, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared28.sieve`. Original heads 316 through 327, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight28_002Part11.lean, lines 10-14, SHA-256 1ddb54c24a826404506ec2867a993358498fcafad59a5268c67320dfbe00f4a7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ca.hex_5c.Def_D1Bound5_SmallPairLightData28RightCached_Definitions
import Definitions.hex_b6.hex_d1.Def_D1Bound5_SmallPairLightData28RightRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared28.right_parallel_002_part11_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 12
      (PairLightPrepared28.rightCached.drop 316) (PairLightPrepared28.rightRows.drop 316) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared28
end
