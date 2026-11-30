-- Prove2me | Theorems.hex_4f.hex_ca.Thm_D1Bound5_PairLightAdaptivePrepared8_right_prefix_006_checked
-- name    : D1Bound5.PairLightAdaptivePrepared8.right_prefix_006_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:47:21.678719+00:00
-- url     : https://prove2.me/theorems/4fca4f7a-29d2-4f49-aa5a-065910a68263
-- title:
--   Selected-floor prefix certificate for prepared pair 8, right list
-- statement:
--   For prepared pair 8, right list, the selected-floor certificate succeeds for at most `194` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared8.sieve`.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight8_006.lean, lines 13-36, SHA-256 78f2ec0415d97dc5740f76a519d462e8ce2b59bbb04cef46a0da63c09ab3f7d4. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_68.hex_5a.Def_D1Bound5_SmallPairLightAdaptiveData8_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared8.right_prefix_006_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 194
      rightCached006 rightRows006 = true := by sorry

end D1Bound5.PairLightAdaptivePrepared8
end
