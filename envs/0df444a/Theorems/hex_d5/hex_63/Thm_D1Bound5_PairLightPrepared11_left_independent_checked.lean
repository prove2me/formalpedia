-- Prove2me | Theorems.hex_d5.hex_63.Thm_D1Bound5_PairLightPrepared11_left_independent_checked
-- name    : D1Bound5.PairLightPrepared11.left_independent_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:06:47.580648+00:00
-- url     : https://prove2.me/theorems/d5631f4c-6293-4f40-a9e6-f994a2ec3ae1
-- title:
--   Pair Light Prepared11 — left independent checked
-- statement:
--   Auxiliary result `PairLightPrepared11.left_independent_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightLeft11.lean, lines 18-33, SHA-256 489527f7b8484c8f8728064ca717191d6b89face009aaf1df34cbfc9e6cbe814. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_5b.hex_cd.Def_D1Bound5_SmallPairLightData11LeftRows_Definitions
import Definitions.hex_b5.hex_5d.Def_D1Bound5_SmallPairLightData11Left_Definitions_001
import Definitions.hex_8b.hex_cd.Def_D1Bound5_SmallPairLightData11Left_Definitions_002

section
namespace D1Bound5.PairLightPrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.D1Bound5.PairLightPrepared11.left_independent_checked :
    pairLightSelectedFloorIndependentBool 0 1 sieve leftCached leftRows = true := by sorry



end D1Bound5.PairLightPrepared11
end
