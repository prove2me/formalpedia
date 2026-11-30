-- Prove2me | Theorems.hex_7a.hex_de.Thm_D1Bound5_PairLightAdaptivePrepared36_left_parallel_002_part02_checked
-- name    : D1Bound5.PairLightAdaptivePrepared36.left_parallel_002_part02_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:08:08.401905+00:00
-- url     : https://prove2.me/theorems/7ade394b-9700-46aa-ab33-d0bbbaee2f07
-- title:
--   Selected-floor prefix certificate for prepared pair 36, left list, part 2
-- statement:
--   For prepared pair 36, left list, part 2, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 2, and the sieve is `PairLightPrepared36.sieve`. Original heads 191 through 202, with every original tail comparison.
-- source:
--   D1Bound5/SmallPairParallelLeft36_002Part02.lean, lines 10-14, SHA-256 dec095a79d1116cc5935948cdbb06738e365bbef017c4d3114c09fd01f43ab4e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7b.hex_61.Def_D1Bound5_SmallPairLightData36LeftCached_Definitions
import Definitions.hex_ca.hex_d2.Def_D1Bound5_SmallPairLightData36LeftRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared36.left_parallel_002_part02_checked :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared36.sieve 12
      (PairLightPrepared36.leftCached.drop 191) (PairLightPrepared36.leftRows.drop 191) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared36
end
