-- Prove2me | Theorems.hex_7a.hex_56.Thm_D1Bound5_PairLightClosurePrepared4_chunk16_checked
-- name    : D1Bound5.PairLightClosurePrepared4.chunk16_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:17:07.688015+00:00
-- url     : https://prove2.me/theorems/7a569d26-fc5e-4a21-94b8-ca72fdbbf201
-- title:
--   Indexed mutation-closure certificate for prepared pair 4
-- statement:
--   For prepared pair 4, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure4Chunk16.lean, lines 8-12, SHA-256 45cc5732d6b93d098ffe03937b7f5e5133e780a9707e2cf32232adb2bc8d63c4. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightClosurePrepared4.chunk16_checked :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 1024) (destinations.drop 1024) = true := by sorry

end D1Bound5.PairLightClosurePrepared4
end
