-- Prove2me | Theorems.hex_93.hex_67.Thm_D1Bound5_PairLightAdaptivePrepared21_right_parallel_003_part14_checked
-- name    : D1Bound5.PairLightAdaptivePrepared21.right_parallel_003_part14_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:27:52.325991+00:00
-- url     : https://prove2.me/theorems/93673261-f848-4d3f-8db0-2e6113869208
-- title:
--   Selected-floor prefix certificate for prepared pair 21, right list, part 14
-- statement:
--   For prepared pair 21, right list, part 14, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared21.sieve`. Original heads 503 through 514, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelRight21_003Part14.lean, lines 10-14, SHA-256 945e1705a4def1d63b8a52519280d5680c2b0070dbfb19cc39e8baa60ebbe478. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3d.hex_c3.Def_D1Bound5_SmallPairLightData21RightCached_Definitions
import Definitions.hex_89.hex_07.Def_D1Bound5_SmallPairLightData21RightRows_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared21.right_parallel_003_part14_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 12
      (PairLightPrepared21.rightCached.drop 503) (PairLightPrepared21.rightRows.drop 503) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared21
end
