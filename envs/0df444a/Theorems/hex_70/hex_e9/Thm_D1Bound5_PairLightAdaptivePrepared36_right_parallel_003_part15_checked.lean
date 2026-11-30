-- Prove2me | Theorems.hex_70.hex_e9.Thm_D1Bound5_PairLightAdaptivePrepared36_right_parallel_003_part15_checked
-- name    : D1Bound5.PairLightAdaptivePrepared36.right_parallel_003_part15_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:09:13.336517+00:00
-- url     : https://prove2.me/theorems/70e91c5a-db08-4bac-ac11-db2717c0a0e6
-- title:
--   Selected-floor prefix certificate for prepared pair 36, right list, part 15
-- statement:
--   For prepared pair 36, right list, part 15, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared36.sieve`. Original heads 467 through 478, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight36_003Part15.lean, lines 10-14, SHA-256 7fbf20950d3ab693ac931f8658498356df45cfa955ede3dcce59cb87b4b336f7. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_13.hex_c7.Def_D1Bound5_SmallPairLightData36RightRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared36.right_parallel_003_part15_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 12
      (PairLightPrepared36.rightCached.drop 467) (PairLightPrepared36.rightRows.drop 467) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared36
end
