-- Prove2me | Theorems.hex_c2.hex_90.Thm_D1Bound5_PairLightPrepared14_left_signatures_checked
-- name    : D1Bound5.PairLightPrepared14.left_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:35:33.562625+00:00
-- url     : https://prove2.me/theorems/c2906af9-1468-402b-89d3-109795276155
-- title:
--   Pair Light Prepared14 — left signatures checked
-- statement:
--   Auxiliary result `PairLightPrepared14.left_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightLeft14.lean, lines 16-18, SHA-256 10628cf5e42f18767c1415f9a8f0aad0342124c383f9d9d555127ce130b5992e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions

section
namespace D1Bound5.PairLightPrepared14
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared14.left_signatures_checked :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true := by sorry





end D1Bound5.PairLightPrepared14
end
