-- Prove2me | Theorems.hex_b7.hex_e3.Thm_D1Bound5_PairLightAdaptivePrepared38_left_coverage_checked
-- name    : D1Bound5.PairLightAdaptivePrepared38.left_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:19:11.806902+00:00
-- url     : https://prove2.me/theorems/b7e30e75-23cc-454b-b2ef-ecca45b9e600
-- title:
--   Pair Light Adaptive Prepared38 — left coverage checked
-- statement:
--   Auxiliary result `PairLightAdaptivePrepared38.left_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAdaptiveValidation38.lean, lines 7-9, SHA-256 94da647f45fbb870d7742bdf2493240f9482b52ca245696bbf536545c404bb29. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d4.hex_c6.Def_D1Bound5_SmallPairLightData38_Definitions_001
import Definitions.hex_e7.hex_fd.Def_D1Bound5_SmallPairLightData38_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared38
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared38.left_coverage_checked :
    decide (PairLightPrepared38.leftCached.map Prod.fst = PairLightPrepared38.leftVertices) = true := by sorry








end D1Bound5.PairLightAdaptivePrepared38
end
