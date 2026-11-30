-- Prove2me | Theorems.hex_73.hex_da.Thm_D1Bound5_PairGraphPrepared26_indexed_chunk128_06_part3_checked
-- name    : D1Bound5.PairGraphPrepared26.indexed_chunk128_06_part3_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T03:14:54.287646+00:00
-- url     : https://prove2.me/theorems/73da7461-607e-4852-aa4d-95d695630487
-- title:
--   Indexed mutation-closure certificate for prepared pair 26, part 3
-- statement:
--   For prepared pair 26, part 3, the indexed closure certificate succeeds for at most `32` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Original global vertex list; exactly 32 aligned witness/destination rows.
-- source:
--   D1Bound5/SmallPairGraphClosure26Chunk128_06Part3.lean, lines 9-14, SHA-256 53fd7184d6a5909b32eb4466ffdf5c457f3f8eb53dc8193425a3012a63f352ef. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_7c.hex_dc.Def_D1Bound5_PairClosureIndexedChunks_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_1c.hex_e2.Def_D1Bound5_SmallPairGraphInputs26_Definitions_001
import Definitions.hex_d9.hex_5b.Def_D1Bound5_SmallPairGraphInputs26_Definitions_002
import Definitions.hex_08.hex_53.Def_D1Bound5_SmallPairGraphWitnessData26_Definitions_001
import Definitions.hex_0d.hex_41.Def_D1Bound5_SmallPairGraphWitnessData26_Definitions_003

section
namespace D1Bound5.PairGraphPrepared26
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared26.indexed_chunk128_06_part3_checked :
    pairIndexedWitnessesPrefixBool smallPairA_26 smallPairB_26 anchorRoot
      (10^1100) smallPairClosure_26 32
      (witnesses.drop 864) (destinations.drop 864) = true := by sorry

end D1Bound5.PairGraphPrepared26
end
