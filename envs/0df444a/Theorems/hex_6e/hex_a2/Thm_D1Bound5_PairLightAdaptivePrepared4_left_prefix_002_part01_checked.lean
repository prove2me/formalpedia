-- Prove2me | Theorems.hex_6e.hex_a2.Thm_D1Bound5_PairLightAdaptivePrepared4_left_prefix_002_part01_checked
-- name    : D1Bound5.PairLightAdaptivePrepared4.left_prefix_002_part01_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:19:43.506353+00:00
-- url     : https://prove2.me/theorems/6ea2cd1e-ae40-4e38-8a94-b765b3283a54
-- title:
--   Selected-floor prefix certificate for prepared pair 4, left list, part 1
-- statement:
--   For prepared pair 4, left list, part 1, the selected-floor certificate succeeds for at most `16` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared4.sieve`. Original heads 168 through 183, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft4_002Part01.lean, lines 11-16, SHA-256 1eb38c8a8839d37a7a2c07d0a46748260f362c10147edd5afbbad80e007a8f4a. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cf.hex_d8.Def_D1Bound5_SmallPairLightData4LeftCached_Definitions
import Definitions.hex_99.hex_ed.Def_D1Bound5_SmallPairLightData4LeftRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared4.left_prefix_002_part01_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 16
      (PairLightPrepared4.leftCached.drop 168)
      (PairLightPrepared4.leftRows.drop 168) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared4
end
