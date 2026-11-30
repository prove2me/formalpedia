-- Prove2me | Theorems.hex_77.hex_3d.Thm_D1Bound5_PairLightAdaptivePrepared4_right_prefix_001_part00_checked
-- name    : D1Bound5.PairLightAdaptivePrepared4.right_prefix_001_part00_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:18:01.086655+00:00
-- url     : https://prove2.me/theorems/773d653d-d412-49b4-9fa0-baa98cc7141b
-- title:
--   Selected-floor prefix certificate for prepared pair 4, right list, part 0
-- statement:
--   For prepared pair 4, right list, part 0, the selected-floor certificate succeeds for at most `13` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared4.sieve`. Original heads 71 through 83, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight4_001Part00.lean, lines 11-16, SHA-256 7282b8f78d9e795650d9b020eef04e71c4db7dbd4e9de2f11bfba03f5a60f731. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_13.hex_2e.Def_D1Bound5_SmallPairLightData4RightRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared4.right_prefix_001_part00_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 13
      (PairLightPrepared4.rightCached.drop 71)
      (PairLightPrepared4.rightRows.drop 71) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared4
end
