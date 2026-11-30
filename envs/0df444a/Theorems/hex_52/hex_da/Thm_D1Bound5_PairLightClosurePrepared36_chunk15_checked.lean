-- Prove2me | Theorems.hex_52.hex_da.Thm_D1Bound5_PairLightClosurePrepared36_chunk15_checked
-- name    : D1Bound5.PairLightClosurePrepared36.chunk15_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:07:31.461692+00:00
-- url     : https://prove2.me/theorems/52dac213-51bb-43e5-ba8b-fb49295d9773
-- title:
--   Indexed mutation-closure certificate for prepared pair 36
-- statement:
--   For prepared pair 36, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both signs retain the full original global destination vertex list.
-- source:
--   D1Bound5/SmallPairPureClosure36Chunk15.lean, lines 8-12, SHA-256 3ec5e1b13a7657733da27ba8e4f62b1fdcb43545fb7bf89ba8cb08403402b500. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_18.hex_32.Def_D1Bound5_SmallPairPureClosureData36Destinations_Definitions
import Definitions.hex_f7.hex_ce.Def_D1Bound5_SmallPairPureClosureData36Vertices_Definitions
import Definitions.hex_c2.hex_b4.Def_D1Bound5_SmallPairPureClosureData36_Definitions

section
namespace D1Bound5.PairLightClosurePrepared36
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightClosurePrepared36.chunk15_checked :
    pairLightIndexedWitnessesPrefixBool 1 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 960) (destinations.drop 960) = true := by sorry

end D1Bound5.PairLightClosurePrepared36
end
