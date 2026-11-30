-- Prove2me | Theorems.hex_99.hex_6d.Thm_D1Bound5_PairLightPrepared20_left_signatures_checked
-- name    : D1Bound5.PairLightPrepared20.left_signatures_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:28:57.95119+00:00
-- url     : https://prove2.me/theorems/996dc05b-1e28-43bd-8e74-0ad31ec364bf
-- title:
--   Pair Light Prepared20 — left signatures checked
-- statement:
--   Auxiliary result `PairLightPrepared20.left_signatures_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightLeft20.lean, lines 13-15, SHA-256 40d9e01bffe2f380241ad601110de24daff418a25d6d96f5c7ee5087ede69153. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0a.hex_c1.Def_D1Bound5_SmallPairLightData20_Definitions_001
import Definitions.hex_33.hex_45.Def_D1Bound5_SmallPairLightData20_Definitions_002

section
namespace D1Bound5.PairLightPrepared20
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.D1Bound5.PairLightPrepared20.left_signatures_checked :
    (leftCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true := by sorry





end D1Bound5.PairLightPrepared20
end
