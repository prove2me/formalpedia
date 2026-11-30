-- Prove2me | Theorems.hex_b1.hex_46.Thm_D1Bound5_PairLightAdaptivePrepared8_right_prefix_002_checked
-- name    : D1Bound5.PairLightAdaptivePrepared8.right_prefix_002_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:47:10.361603+00:00
-- url     : https://prove2.me/theorems/b1461a63-65ad-4de6-9c67-004645b308cc
-- title:
--   Selected-floor prefix certificate for prepared pair 8, right list
-- statement:
--   For prepared pair 8, right list, the selected-floor certificate succeeds for at most `71` head rows of the supplied cached vertex list. Each selected head is checked against its complete remaining tail, including vertices beyond the end of this chunk. The quadratic coordinate parameters are τ = 0 and ν = 1, and the sieve is `PairLightPrepared8.sieve`.
-- source:
--   D1Bound5/SmallPairLightAdaptiveRight8_002.lean, lines 15-50, SHA-256 863a5830e3a258f4702fdf51507ba9bef2746049aeb5110716653fc53c1f4c60. Project: https://github.com/tomislav-math/d1-bound5-lean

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

theorem _root_.D1Bound5.PairLightAdaptivePrepared8.right_prefix_002_checked :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 71
      rightCached002 rightRows002 = true := by sorry

end D1Bound5.PairLightAdaptivePrepared8
end
