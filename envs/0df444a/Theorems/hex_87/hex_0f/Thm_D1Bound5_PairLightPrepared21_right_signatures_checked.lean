-- Prove2me | Theorems.hex_87.hex_0f.Thm_D1Bound5_PairLightPrepared21_right_signatures_checked
-- name    : D1Bound5.PairLightPrepared21.right_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:26:03.371924+00:00
-- url     : https://prove2.me/theorems/870fa08a-6116-4f84-a10b-22b71d7d5770
-- title:
--   Pair Light Prepared21 — right signatures checked
-- statement:
--   Auxiliary result `PairLightPrepared21.right_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight21.lean, lines 16-18, SHA-256 a895485463aa85af719f17c007bcede4368f4c2ffa421fb2fdfb0cafffe04033. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3d.hex_c3.Def_D1Bound5_SmallPairLightData21RightCached_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions

section
namespace D1Bound5.PairLightPrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared21.right_signatures_checked :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true := by sorry





end D1Bound5.PairLightPrepared21
end
