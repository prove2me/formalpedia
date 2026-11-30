-- Prove2me | Theorems.hex_ce.hex_cb.Thm_D1Bound5_PairLightAdaptivePrepared21_right_prefix_003_checked
-- name    : D1Bound5.PairLightAdaptivePrepared21.right_prefix_003_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:22:52.865988+00:00
-- url     : https://prove2.me/theorems/cecbf0d0-2547-407f-996a-074d29a91985
-- title:
--   Selected-floor prefix certificate for prepared pair 21, right list
-- statement:
--   For prepared pair 21, right list, the selected-floor certificate succeeds for at most `189` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 1 and ν = 1, and the sieve is `PairLightPrepared21.sieve`.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight21_003.lean, lines 24-119, SHA-256 7296a11e0ac5252888f6f5badd5dbc047cfff56d326b782327ac301d8e855f3c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_8b.hex_e6.Def_D1Bound5_SmallPairLightAdaptiveData21_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared21.right_prefix_003_checked :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 189
      rightCached003 rightRows003 = true := by sorry

end D1Bound5.PairLightAdaptivePrepared21
end
