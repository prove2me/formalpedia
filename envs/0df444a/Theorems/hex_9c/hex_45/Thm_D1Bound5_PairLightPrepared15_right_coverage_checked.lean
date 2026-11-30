-- Prove2me | Theorems.hex_9c.hex_45.Thm_D1Bound5_PairLightPrepared15_right_coverage_checked
-- name    : D1Bound5.PairLightPrepared15.right_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:19:26.589819+00:00
-- url     : https://prove2.me/theorems/9c4562af-efcd-4cbd-a96c-9b9c2725077f
-- title:
--   Pair Light Prepared15 — right coverage checked
-- statement:
--   Auxiliary result `PairLightPrepared15.right_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight15.lean, lines 11-13, SHA-256 f122f5a14b5ba433de1c629d7e0e021895701c1fee8fa2ab2313cb777c4e70f0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_8a.hex_96.Def_D1Bound5_SmallPairLightData15RightVertices_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared15.right_coverage_checked :
    decide (rightCached.map Prod.fst = rightVertices) = true := by sorry







end D1Bound5.PairLightPrepared15
end
