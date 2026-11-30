-- Prove2me | Theorems.hex_5f.hex_2d.Thm_D1Bound5_PairLightAdaptivePrepared26_left_prefix_003_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.left_prefix_003_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:45:55.394774+00:00
-- url     : https://prove2.me/theorems/5f2d8026-ab8e-49b9-862a-ab7d3b92c64b
-- title:
--   Selected-floor prefix certificate for prepared pair 26, left list
-- statement:
--   For prepared pair 26, left list, the selected-floor certificate succeeds for at most `73` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Exact original head block with every complete later-vertex tail retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveLeft26_003.lean, lines 13-55, SHA-256 9c4fd8b3dc4619bc023ac961a14ec39bfe538edd9b1df6d6d6ae22833957dae3. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.left_prefix_003_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 73
      leftCached003 leftRows003 = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
