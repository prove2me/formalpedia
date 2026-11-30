-- Prove2me | Theorems.hex_d3.hex_7c.Thm_D1Bound5_PairLightAdaptivePrepared46_right_signatures_checked
-- name    : D1Bound5.PairLightAdaptivePrepared46.right_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:46:36.676047+00:00
-- url     : https://prove2.me/theorems/d37cabd6-ea91-46d7-b6ba-c7e50f1737cb
-- title:
--   Pair Light Adaptive Prepared46 — right signatures checked
-- statement:
--   Auxiliary result `PairLightAdaptivePrepared46.right_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAdaptiveValidation46.lean, lines 20-23, SHA-256 3bd0d7c3be7939a8d9b4574daaac7e8327673aa43ccbd104bb79f0896f6d44a2. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_ff.hex_17.Def_D1Bound5_SmallPairLightData46Right_Definitions_002

section
namespace D1Bound5.PairLightAdaptivePrepared46
set_option maxRecDepth 100000
set_option maxHeartbeats 0







theorem _root_.D1Bound5.PairLightAdaptivePrepared46.right_signatures_checked :
    (PairLightPrepared46.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared46.sieve x.1)) = true := by sorry


end D1Bound5.PairLightAdaptivePrepared46
end
