-- Prove2me | Theorems.hex_cd.hex_08.Thm_D1Bound5_PairLightClosurePrepared4_chunk07_checked
-- name    : D1Bound5.PairLightClosurePrepared4.chunk07_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:05:49.058978+00:00
-- url     : https://prove2.me/theorems/cd088010-d660-4d6c-8515-1f4a11ce9656
-- title:
--   Indexed mutation-closure certificate for prepared pair 4
-- statement:
--   For prepared pair 4, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure4Chunk07.lean, lines 8-12, SHA-256 88abaeec955488e76cfdeae1d955212989df92dda084211f6fce7489a18a5b45. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_56.hex_56.Def_D1Bound5_SmallPairPureClosureData4Destinations_Definitions
import Definitions.hex_3f.hex_41.Def_D1Bound5_SmallPairPureClosureData4Vertices_Definitions
import Definitions.hex_da.hex_0a.Def_D1Bound5_SmallPairPureClosureData4_Definitions

section
namespace D1Bound5.PairLightClosurePrepared4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared4.chunk07_checked :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 448) (destinations.drop 448) = true := by sorry

end D1Bound5.PairLightClosurePrepared4
end
