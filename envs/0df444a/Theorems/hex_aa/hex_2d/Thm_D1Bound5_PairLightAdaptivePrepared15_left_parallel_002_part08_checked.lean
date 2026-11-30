-- Prove2me | Theorems.hex_aa.hex_2d.Thm_D1Bound5_PairLightAdaptivePrepared15_left_parallel_002_part08_checked
-- name    : D1Bound5.PairLightAdaptivePrepared15.left_parallel_002_part08_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:06:44.256627+00:00
-- url     : https://prove2.me/theorems/aa2de49a-55d5-4e1f-9650-57e2c80b65cc
-- title:
--   Selected-floor prefix certificate for prepared pair 15, left list, part 8
-- statement:
--   For prepared pair 15, left list, part 8, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 2, and the sieve is `PairLightPrepared15.sieve`. Original heads 310 through 321, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft15_002Part08.lean, lines 10-14, SHA-256 534dc99dcb91418d797fee5c45f10a1d3dd245cf134d21e4d5a728bce6d6a944. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_65.Def_D1Bound5_SmallPairLightData15LeftCached_Definitions
import Definitions.hex_ff.hex_06.Def_D1Bound5_SmallPairLightData15LeftRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared15.left_parallel_002_part08_checked :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 12
      (PairLightPrepared15.leftCached.drop 310) (PairLightPrepared15.leftRows.drop 310) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared15
end
