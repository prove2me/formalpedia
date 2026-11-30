-- Prove2me | Theorems.hex_ab.hex_b6.Thm_D1Bound5_PairLightClosurePrepared14_chunk06_checked
-- name    : D1Bound5.PairLightClosurePrepared14.chunk06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:30:40.433911+00:00
-- url     : https://prove2.me/theorems/abb6ddf4-bda2-4615-a65b-9e26b9002931
-- title:
--   Indexed mutation-closure certificate for prepared pair 14
-- statement:
--   For prepared pair 14, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure14Chunk06.lean, lines 8-12, SHA-256 e900bb5cf9ccb54a6d1fe569d484bf1a006ee13070729282c218a42352771202. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_1c.hex_07.Def_D1Bound5_SmallPairPureClosureData14Destinations_Definitions
import Definitions.hex_d2.hex_34.Def_D1Bound5_SmallPairPureClosureData14Vertices_Definitions
import Definitions.hex_74.hex_a0.Def_D1Bound5_SmallPairPureClosureData14_Definitions

section
namespace D1Bound5.PairLightClosurePrepared14
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared14.chunk06_checked :
    pairLightIndexedWitnessesPrefixBool 0 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 384) (destinations.drop 384) = true := by sorry

end D1Bound5.PairLightClosurePrepared14
end
