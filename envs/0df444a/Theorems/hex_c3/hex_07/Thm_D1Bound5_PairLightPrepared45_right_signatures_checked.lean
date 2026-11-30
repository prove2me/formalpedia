-- Prove2me | Theorems.hex_c3.hex_07.Thm_D1Bound5_PairLightPrepared45_right_signatures_checked
-- name    : D1Bound5.PairLightPrepared45.right_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:44:51.301999+00:00
-- url     : https://prove2.me/theorems/c30719bb-9a86-4fc6-bae6-ee07134f2c7c
-- title:
--   Pair Light Prepared45 — right signatures checked
-- statement:
--   Auxiliary result `PairLightPrepared45.right_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight45.lean, lines 15-17, SHA-256 10f97ddce5040ab7d5427e03351960110d5781db164d1b0eebc3d1697270c570. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8d.hex_86.Def_D1Bound5_SmallPairLightData45_Definitions_001
import Definitions.hex_af.hex_17.Def_D1Bound5_SmallPairLightData45_Definitions_004

section
namespace D1Bound5.PairLightPrepared45
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared45.right_signatures_checked :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true := by sorry





end D1Bound5.PairLightPrepared45
end
