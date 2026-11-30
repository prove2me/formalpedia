-- Prove2me | Theorems.hex_4f.hex_3e.Thm_D1Bound5_PairLightClosurePrepared28_chunk15_checked
-- name    : D1Bound5.PairLightClosurePrepared28.chunk15_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:58:32.534593+00:00
-- url     : https://prove2.me/theorems/4f3eba95-e3f0-4c8e-ae5e-04830e364a10
-- title:
--   Indexed mutation-closure certificate for prepared pair 28
-- statement:
--   For prepared pair 28, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure28Chunk15.lean, lines 8-12, SHA-256 c88ef50c86a748e5909a63de396c7a48ccea33f134415923aac34a936261a87b. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_1f.hex_19.Def_D1Bound5_SmallPairPureClosureData28Destinations_Definitions
import Definitions.hex_b2.hex_12.Def_D1Bound5_SmallPairPureClosureData28Vertices_Definitions
import Definitions.hex_d7.hex_af.Def_D1Bound5_SmallPairPureClosureData28_Definitions

section
namespace D1Bound5.PairLightClosurePrepared28
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared28.chunk15_checked :
    pairLightIndexedWitnessesPrefixBool 1 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 960) (destinations.drop 960) = true := by sorry

end D1Bound5.PairLightClosurePrepared28
end
