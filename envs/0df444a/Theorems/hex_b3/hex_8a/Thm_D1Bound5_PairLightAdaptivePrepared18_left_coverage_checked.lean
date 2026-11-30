-- Prove2me | Theorems.hex_b3.hex_8a.Thm_D1Bound5_PairLightAdaptivePrepared18_left_coverage_checked
-- name    : D1Bound5.PairLightAdaptivePrepared18.left_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:20:24.594239+00:00
-- url     : https://prove2.me/theorems/b38a6a9a-9e11-40bb-8b99-ed831080c94a
-- title:
--   Pair Light Adaptive Prepared18 — left coverage checked
-- statement:
--   Auxiliary result `PairLightAdaptivePrepared18.left_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAdaptiveValidation18.lean, lines 7-9, SHA-256 fc7f8483d47b43e79a08dba073a32a5a384636c4104f075e5dd0814a206a21d0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_f0.hex_44.Def_D1Bound5_SmallPairLightData18_Definitions_001
import Definitions.hex_11.hex_67.Def_D1Bound5_SmallPairLightData18_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared18
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightAdaptivePrepared18.left_coverage_checked :
    decide (PairLightPrepared18.leftCached.map Prod.fst = PairLightPrepared18.leftVertices) = true := by sorry








end D1Bound5.PairLightAdaptivePrepared18
end
