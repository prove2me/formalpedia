-- Prove2me | Theorems.hex_ce.hex_ac.Thm_D1Bound5_smallTripleSeeds_7_checked
-- name    : D1Bound5.smallTripleSeeds_7_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T00:43:19.883417+00:00
-- url     : https://prove2.me/theorems/ceac6037-fce3-457c-b60a-5a167ec08196
-- title:
--   Small Triple Seeds 7 checked
-- statement:
--   Auxiliary result `smallTripleSeeds_7_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallTripleExtensionData7.lean, lines 131-134, SHA-256 784947cee6255504e305aae62572ff2231ec8392139ceb2d3615de8ad4f2c5f3. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_a3.hex_06.Def_D1Bound5_PairSeedDisks_Definitions
import Definitions.hex_a5.hex_13.Def_D1Bound5_SmallTripleExtensionData7_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000









theorem _root_.D1Bound5.smallTripleSeeds_7_checked :
    pairSeedsCoveredBool smallTripleAnchorA_7 smallTripleAnchorB_7
      seedRootDisk_1_1 smallTriplePairClosure_7 = true := by sorry







end D1Bound5
end
