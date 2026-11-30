-- Prove2me | Theorems.hex_98.hex_62.Thm_D1Bound5_PairLightClosurePrepared8_chunk06_checked
-- name    : D1Bound5.PairLightClosurePrepared8.chunk06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:13:36.660922+00:00
-- url     : https://prove2.me/theorems/986289a3-e60e-441e-a353-6aaa168bca74
-- title:
--   Indexed mutation-closure certificate for prepared pair 8
-- statement:
--   For prepared pair 8, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure8Chunk06.lean, lines 8-12, SHA-256 a62ac3608d057d86ec79087dc6eff83e193bd97974fc577c81febfc186119561. Project: https://github.com/tomislav-math/d1-bound5-lean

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


theorem _root_.D1Bound5.PairLightClosurePrepared8.chunk06_checked :
    pairLightIndexedWitnessesPrefixBool 0 1 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 384) (destinations.drop 384) = true := by sorry

end D1Bound5.PairLightClosurePrepared8
end
