-- Prove2me | Theorems.hex_b3.hex_a0.Thm_D1Bound5_PairLightClosurePrepared15_chunk12_checked
-- name    : D1Bound5.PairLightClosurePrepared15.chunk12_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:59:04.100018+00:00
-- url     : https://prove2.me/theorems/b3a0ef96-c91e-4361-b751-483c66bd5b15
-- title:
--   Indexed mutation-closure certificate for prepared pair 15
-- statement:
--   For prepared pair 15, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure15Chunk12.lean, lines 8-12, SHA-256 cc17b86e9d8d6e54d0f9f6317bc8683cafce231a99dd1fb33b7196ea667a04db. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_c2.hex_ff.Def_D1Bound5_SmallPairPureClosureData15Destinations_Definitions
import Definitions.hex_40.hex_4a.Def_D1Bound5_SmallPairPureClosureData15Vertices_Definitions
import Definitions.hex_8f.hex_18.Def_D1Bound5_SmallPairPureClosureData15_Definitions

section
namespace D1Bound5.PairLightClosurePrepared15
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared15.chunk12_checked :
    pairLightIndexedWitnessesPrefixBool 0 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 768) (destinations.drop 768) = true := by sorry

end D1Bound5.PairLightClosurePrepared15
end
