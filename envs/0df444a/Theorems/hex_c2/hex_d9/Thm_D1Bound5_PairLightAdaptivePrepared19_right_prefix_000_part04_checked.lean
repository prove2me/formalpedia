-- Prove2me | Theorems.hex_c2.hex_d9.Thm_D1Bound5_PairLightAdaptivePrepared19_right_prefix_000_part04_checked
-- name    : D1Bound5.PairLightAdaptivePrepared19.right_prefix_000_part04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:22:53.854002+00:00
-- url     : https://prove2.me/theorems/c2d9a888-b472-45d4-acfb-c6864d8310d5
-- title:
--   Selected-floor prefix certificate for prepared pair 19, right list, part 4
-- statement:
--   For prepared pair 19, right list, part 4, the selected-floor certificate succeeds for at most `12` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared19.sieve`. Original heads 48 through 59, each checked against its complete tail.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight19_000Part04.lean, lines 11-16, SHA-256 c40055f23c610647cb5eb4093a027f40ada0eccc7ec5b4913b83932e80a3eceb. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_a6.hex_f1.Def_D1Bound5_SmallPairLightData19RightRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared19
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared19.right_prefix_000_part04_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 12
      (PairLightPrepared19.rightCached.drop 48)
      (PairLightPrepared19.rightRows.drop 48) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared19
end
