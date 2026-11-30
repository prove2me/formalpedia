-- Prove2me | Theorems.hex_98.hex_92.Thm_D1Bound5_PairLightAdaptivePrepared29_left_prefix_001_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared29.left_prefix_001_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:00:50.279556+00:00
-- url     : https://prove2.me/theorems/98929bb9-9c8c-4482-89e8-c9d616171c85
-- title:
--   Selected-floor prefix certificate for prepared pair 29, left list, part 0
-- statement:
--   For prepared pair 29, left list, part 0, the selected-floor certificate succeeds for at most `38` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared29.sieve`. Original heads 126 through 163, each compared with its entire remaining tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft29_001Part00.lean, lines 7-11, SHA-256 a5040bc9c71e445f1c38e6371444eb7647706c9e9a605659944860b11a252000. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_58.hex_a9.Def_D1Bound5_SmallPairLightAdaptiveData29_Definitions
import Definitions.hex_60.hex_45.Def_D1Bound5_SmallPairLightData29Left_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared29
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared29.left_prefix_001_part00_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared29.sieve 38
      (leftCached001.drop 0) (leftRows001.drop 0) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared29
end
