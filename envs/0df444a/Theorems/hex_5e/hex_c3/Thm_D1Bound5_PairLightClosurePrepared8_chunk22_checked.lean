-- Prove2me | Theorems.hex_5e.hex_c3.Thm_D1Bound5_PairLightClosurePrepared8_chunk22_checked
-- name    : D1Bound5.PairLightClosurePrepared8.chunk22_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:03:15.772169+00:00
-- url     : https://prove2.me/theorems/5ec383b3-718d-45f4-8138-226b4302fd50
-- title:
--   Indexed mutation-closure certificate for prepared pair 8
-- statement:
--   For prepared pair 8, the indexed closure certificate succeeds for at most `29` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure8Chunk22.lean, lines 8-12, SHA-256 356487394f4988683eb5bd037e6a1cf489063ae3923d290811be0dfd28eef6da. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_b1.hex_69.Def_D1Bound5_SmallPairPureClosureData8Destinations_Definitions
import Definitions.hex_9f.hex_19.Def_D1Bound5_SmallPairPureClosureData8Vertices_Definitions
import Definitions.hex_11.hex_16.Def_D1Bound5_SmallPairPureClosureData8_Definitions

section
namespace D1Bound5.PairLightClosurePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared8.chunk22_checked :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 29
      (witnesses.drop 1408) (destinations.drop 1408) = true := by sorry

end D1Bound5.PairLightClosurePrepared8
end
