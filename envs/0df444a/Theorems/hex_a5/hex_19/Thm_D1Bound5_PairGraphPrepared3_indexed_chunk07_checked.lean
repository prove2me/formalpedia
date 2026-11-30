-- Prove2me | Theorems.hex_a5.hex_19.Thm_D1Bound5_PairGraphPrepared3_indexed_chunk07_checked
-- name    : D1Bound5.PairGraphPrepared3.indexed_chunk07_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:42:33.704935+00:00
-- url     : https://prove2.me/theorems/a519e30a-369c-4642-abfe-e9233fd06b5f
-- title:
--   Indexed mutation-closure certificate for prepared pair 3
-- statement:
--   For prepared pair 3, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both mutation signs use the complete original destination vertex list.
-- source:
--   D1Bound5/SmallPairGraphClosure3Chunk07.lean, lines 13-39, SHA-256 d9f41ba3ffff1a8a51f106c48f052492da9dce4a0487bdff025efed3b9f9685e. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_7c.hex_dc.Def_D1Bound5_PairClosureIndexedChunks_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_87.hex_99.Def_D1Bound5_SmallPairGraphInputs3_Definitions_001
import Definitions.hex_ed.hex_a4.Def_D1Bound5_SmallPairGraphInputs3_Definitions_002
import Definitions.hex_9f.hex_bb.Def_D1Bound5_SmallPairGraphWitnessData3_Definitions_001
import Definitions.hex_ee.hex_d4.Def_D1Bound5_SmallPairGraphWitnessData3_Definitions_003

section
namespace D1Bound5.PairGraphPrepared3
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared3.indexed_chunk07_checked :
    pairIndexedWitnessesPrefixBool smallPairA_3 smallPairB_3 anchorRoot
      (10^1100) smallPairClosure_3 64
      (witnesses.drop 448) (destinations.drop 448) = true := by sorry

end D1Bound5.PairGraphPrepared3
end
