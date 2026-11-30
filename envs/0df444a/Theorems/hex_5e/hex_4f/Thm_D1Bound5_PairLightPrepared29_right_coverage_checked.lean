-- Prove2me | Theorems.hex_5e.hex_4f.Thm_D1Bound5_PairLightPrepared29_right_coverage_checked
-- name    : D1Bound5.PairLightPrepared29.right_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:36:48.999955+00:00
-- url     : https://prove2.me/theorems/5e4fd629-063b-417e-8f66-443108fd200b
-- title:
--   Pair Light Prepared29 — right coverage checked
-- statement:
--   Auxiliary result `PairLightPrepared29.right_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight29.lean, lines 10-12, SHA-256 80c7ed9a3fdaf1f16f1f6fbad169c6a434e215d92c6e4aeb615d65eb3d227578. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cb.hex_91.Def_D1Bound5_SmallPairLightData29Right_Definitions_001
import Definitions.hex_5d.hex_64.Def_D1Bound5_SmallPairLightData29Right_Definitions_002

section
namespace D1Bound5.PairLightPrepared29
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared29.right_coverage_checked :
    decide (rightCached.map Prod.fst = rightVertices) = true := by sorry







end D1Bound5.PairLightPrepared29
end
