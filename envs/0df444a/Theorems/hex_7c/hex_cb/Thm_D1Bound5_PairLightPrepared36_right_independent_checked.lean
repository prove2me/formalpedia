-- Prove2me | Theorems.hex_7c.hex_cb.Thm_D1Bound5_PairLightPrepared36_right_independent_checked
-- name    : D1Bound5.PairLightPrepared36.right_independent_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:18:11.576726+00:00
-- url     : https://prove2.me/theorems/7ccb278f-8f76-4c61-9a6e-8536231c70a8
-- title:
--   Pair Light Prepared36 — right independent checked
-- statement:
--   Auxiliary result `PairLightPrepared36.right_independent_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightRight36.lean, lines 20-45, SHA-256 9100cfea8ccbb4cae74a5787525e16fb16fbcc63c53188bf2450d3232c47a459. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c0.hex_16.Def_D1Bound5_SmallPairLightData36RightCached_Definitions
import Definitions.hex_13.hex_c7.Def_D1Bound5_SmallPairLightData36RightRows_Definitions
import Definitions.hex_db.hex_5a.Def_D1Bound5_SmallPairLightData36Sieve_Definitions

section
namespace D1Bound5.PairLightPrepared36
set_option maxRecDepth 100000
set_option maxHeartbeats 0





theorem _root_.D1Bound5.PairLightPrepared36.right_independent_checked :
    pairLightSelectedFloorIndependentBool 1 2 sieve rightCached rightRows = true := by sorry



end D1Bound5.PairLightPrepared36
end
