-- Prove2me | Theorems.hex_d2.hex_d8.Thm_D1Bound5_PairLightAdaptivePrepared6_left_prefix_001_part04_checked
-- name    : D1Bound5.PairLightAdaptivePrepared6.left_prefix_001_part04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:28:03.478283+00:00
-- url     : https://prove2.me/theorems/d2d84c62-617f-4b97-a78e-78aa0c644979
-- title:
--   Selected-floor prefix certificate for prepared pair 6, left list, part 4
-- statement:
--   For prepared pair 6, left list, part 4, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared6.sieve`. Original heads 110 through 121, retaining complete original tails.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft6_001Part04.lean, lines 11-16, SHA-256 4e619f71b186c9699794d080cf481a6d64e66b8d325bb7f05001f3856d064471. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_11.hex_d9.Def_D1Bound5_SmallPairLightData6LeftCached_Definitions
import Definitions.hex_db.hex_67.Def_D1Bound5_SmallPairLightData6LeftRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared6.left_prefix_001_part04_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 12
      (PairLightPrepared6.leftCached.drop 110)
      (PairLightPrepared6.leftRows.drop 110) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared6
end
