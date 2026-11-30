-- Prove2me | Theorems.hex_92.hex_ad.Thm_D1Bound5_PairGraphPrepared37_indexed_checked
-- name    : D1Bound5.PairGraphPrepared37.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:10:33.94802+00:00
-- url     : https://prove2.me/theorems/92ad6bc2-b616-4fbc-bc9f-e198aa60d004
-- title:
--   Pair Graph Prepared37 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared37.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure37.lean, lines 22-130, SHA-256 22f56e380519bc3957a3254f19fade940b347c7f1e2a204e28d8901e2f0cc0c0. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_b4.hex_cf.Def_D1Bound5_SmallPairGraphInputs37_Definitions_001
import Definitions.hex_2d.hex_10.Def_D1Bound5_SmallPairGraphInputs37_Definitions_002
import Definitions.hex_e1.hex_0c.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_001
import Definitions.hex_7f.hex_dc.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_003

section
set_option autoImplicit false

namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared37

theorem _root_.D1Bound5.PairGraphPrepared37.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_37 smallPairB_37 anchorRoot
      (10^1100) smallPairClosure_37 witnesses destinations = true := by sorry



end D1Bound5
end
