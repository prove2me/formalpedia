-- Prove2me | Theorems.hex_4d.hex_2f.Thm_D1Bound5_PairLightAdaptivePrepared23_right_parallel_002_part09_checked
-- name    : D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part09_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:04:43.734648+00:00
-- url     : https://prove2.me/theorems/4d2f3c1a-5269-48c5-bcaa-78bbcae4525a
-- title:
--   Selected-floor prefix certificate for prepared pair 23, right list, part 9
-- statement:
--   For prepared pair 23, right list, part 9, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared23.sieve`. Original heads 322 through 333, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight23_002Part09.lean, lines 10-14, SHA-256 b9db543e04d0dc3e5bd0c3768579e2ca784de5ab81026e3710d86f2bee6f3f6b. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_bf.hex_e8.Def_D1Bound5_SmallPairLightData23RightRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part09_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.rightCached.drop 322) (PairLightPrepared23.rightRows.drop 322) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared23
end
