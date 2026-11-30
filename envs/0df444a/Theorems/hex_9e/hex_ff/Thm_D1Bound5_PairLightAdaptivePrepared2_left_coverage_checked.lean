-- Prove2me | Theorems.hex_9e.hex_ff.Thm_D1Bound5_PairLightAdaptivePrepared2_left_coverage_checked
-- name    : D1Bound5.PairLightAdaptivePrepared2.left_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:10:05.24504+00:00
-- url     : https://prove2.me/theorems/9eff990e-d7e7-4299-80ab-1f9fbc93ccec
-- title:
--   Pair Light Adaptive Prepared2 — left coverage checked
-- statement:
--   Auxiliary result `PairLightAdaptivePrepared2.left_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAdaptiveValidation2.lean, lines 7-9, SHA-256 04bf4c30b9c0b2afddd9e99485e3b9e53f0e18a8d150d4e1feb36f669d89a30c. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_81.hex_3c.Def_D1Bound5_SmallPairLightData2_Definitions_001
import Definitions.hex_b6.hex_1a.Def_D1Bound5_SmallPairLightData2_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared2.left_coverage_checked :
    decide (PairLightPrepared2.leftCached.map Prod.fst = PairLightPrepared2.leftVertices) = true := by sorry








end D1Bound5.PairLightAdaptivePrepared2
end
