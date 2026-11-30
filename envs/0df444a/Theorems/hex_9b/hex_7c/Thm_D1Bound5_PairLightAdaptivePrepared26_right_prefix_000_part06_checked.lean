-- Prove2me | Theorems.hex_9b.hex_7c.Thm_D1Bound5_PairLightAdaptivePrepared26_right_prefix_000_part06_checked
-- name    : D1Bound5.PairLightAdaptivePrepared26.right_prefix_000_part06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:28:58.981474+00:00
-- url     : https://prove2.me/theorems/9b7ca973-4816-4b05-b4ea-d5376eed5b81
-- title:
--   Selected-floor prefix certificate for prepared pair 26, right list, part 6
-- statement:
--   For prepared pair 26, right list, part 6, the selected-floor certificate succeeds for at most `3` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared26.sieve`. Heads 18 through 20 of the original first block; every full tail is retained.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight26_000Part06.lean, lines 7-11, SHA-256 729b50e2da1f3e5d50ea19c9c6adf3a4de9986f4d9844b49fa730f7f2b75bebd. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_de.hex_9e.Def_D1Bound5_SmallPairLightAdaptiveData26_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared26
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairLightAdaptivePrepared26.right_prefix_000_part06_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared26.sieve 3
      (rightCached000.drop 18) (rightRows000.drop 18) = true := by sorry

end D1Bound5.PairLightAdaptivePrepared26
end
