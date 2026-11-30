-- Prove2me | Theorems.hex_7c.hex_1a.Thm_D1Bound5_PairLightPrepared35_right_independent_checked
-- name    : D1Bound5.PairLightPrepared35.right_independent_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:23:33.839983+00:00
-- url     : https://prove2.me/theorems/7c1a7388-b3a3-41cf-aa00-e9b15c6bcbad
-- title:
--   Pair Light Prepared35 — right independent checked
-- statement:
--   Auxiliary result `PairLightPrepared35.right_independent_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight35.lean, lines 18-33, SHA-256 5984b09d998e3cc2f7dc3db86231c086198bd7e01bf329f6cc31a2e6739da2bd. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001
import Definitions.hex_e3.hex_c8.Def_D1Bound5_SmallPairLightData35Right_Definitions_002
import Definitions.hex_70.hex_8c.Def_D1Bound5_SmallPairLightData35Right_Definitions_003

section
namespace D1Bound5.PairLightPrepared35
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.D1Bound5.PairLightPrepared35.right_independent_checked :
    pairLightSelectedFloorIndependentBool 1 2 sieve rightCached rightRows = true := by sorry



end D1Bound5.PairLightPrepared35
end
