-- Prove2me | Theorems.hex_54.hex_35.Thm_D1Bound5_PairLightAdaptivePrepared20_left_coverage_checked
-- name    : D1Bound5.PairLightAdaptivePrepared20.left_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:29:14.901121+00:00
-- url     : https://prove2.me/theorems/5435de6c-8880-43aa-bbb7-a7c2293498bb
-- title:
--   Pair Light Adaptive Prepared20 — left coverage checked
-- statement:
--   Auxiliary result `PairLightAdaptivePrepared20.left_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAdaptiveValidation20.lean, lines 7-9, SHA-256 e259ce27ca747b225e8781a98dd62e9401b9ceb60658d9212fbff75221542406. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0a.hex_c1.Def_D1Bound5_SmallPairLightData20_Definitions_001
import Definitions.hex_33.hex_45.Def_D1Bound5_SmallPairLightData20_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared20
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared20.left_coverage_checked :
    decide (PairLightPrepared20.leftCached.map Prod.fst = PairLightPrepared20.leftVertices) = true := by sorry








end D1Bound5.PairLightAdaptivePrepared20
end
