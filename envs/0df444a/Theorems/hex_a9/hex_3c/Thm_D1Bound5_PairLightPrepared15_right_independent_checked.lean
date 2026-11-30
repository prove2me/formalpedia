-- Prove2me | Theorems.hex_a9.hex_3c.Thm_D1Bound5_PairLightPrepared15_right_independent_checked
-- name    : D1Bound5.PairLightPrepared15.right_independent_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:19:36.828398+00:00
-- url     : https://prove2.me/theorems/a93c44b3-8bf0-4988-8740-cc5230bc3e72
-- title:
--   Pair Light Prepared15 — right independent checked
-- statement:
--   Auxiliary result `PairLightPrepared15.right_independent_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight15.lean, lines 19-39, SHA-256 f122f5a14b5ba433de1c629d7e0e021895701c1fee8fa2ab2313cb777c4e70f0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_62.hex_b6.Def_D1Bound5_SmallPairLightData15RightRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions

section
namespace D1Bound5.PairLightPrepared15
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.D1Bound5.PairLightPrepared15.right_independent_checked :
    pairLightSelectedFloorIndependentBool 0 2 sieve rightCached rightRows = true := by sorry



end D1Bound5.PairLightPrepared15
end
