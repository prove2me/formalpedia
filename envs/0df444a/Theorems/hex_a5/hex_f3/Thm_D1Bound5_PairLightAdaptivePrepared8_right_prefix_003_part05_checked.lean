-- Prove2me | Theorems.hex_a5.hex_f3.Thm_D1Bound5_PairLightAdaptivePrepared8_right_prefix_003_part05_checked
-- name    : D1Bound5.PairLightAdaptivePrepared8.right_prefix_003_part05_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:56:45.311032+00:00
-- url     : https://prove2.me/theorems/a5f3fbf1-45aa-47db-824c-22256b8deeb1
-- title:
--   Selected-floor prefix certificate for prepared pair 8, right list, part 5
-- statement:
--   For prepared pair 8, right list, part 5, the selected-floor certificate succeeds for at most `14` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared8.sieve`. Original heads 260 through 273, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight8_003Part05.lean, lines 11-16, SHA-256 83bc1f2c942522020aff7745f9cf9696b07985e42aeed91560c1213a15651dd0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0d.hex_69.Def_D1Bound5_SmallPairLightData8RightCached_Definitions
import Definitions.hex_28.hex_4c.Def_D1Bound5_SmallPairLightData8RightRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared8.right_prefix_003_part05_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 14
      (PairLightPrepared8.rightCached.drop 260)
      (PairLightPrepared8.rightRows.drop 260) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared8
end
