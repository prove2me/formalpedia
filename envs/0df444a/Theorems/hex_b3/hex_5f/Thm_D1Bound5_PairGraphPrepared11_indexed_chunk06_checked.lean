-- Prove2me | Theorems.hex_b3.hex_5f.Thm_D1Bound5_PairGraphPrepared11_indexed_chunk06_checked
-- name    : D1Bound5.PairGraphPrepared11.indexed_chunk06_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:41:14.284612+00:00
-- url     : https://prove2.me/theorems/b35f8f39-9621-41c4-bb30-257cad236740
-- title:
--   Indexed mutation-closure certificate for prepared pair 11
-- statement:
--   For prepared pair 11, the indexed closure certificate succeeds for at most `64` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both mutation signs use the complete original destination vertex list.
-- source:
--   D1Bound5/SmallPairGraphClosure11Chunk06.lean, lines 9-14, SHA-256 8472768d682109ddb1d4d23313c75b962b3bd6856d4cc1bae1e8181bbbbc84fa. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_a4.hex_36.Def_D1Bound5_SmallPairGraphInputs11_Definitions_001
import Definitions.hex_b9.hex_09.Def_D1Bound5_SmallPairGraphWitnessData11_Definitions_001
import Definitions.hex_8a.hex_32.Def_D1Bound5_SmallPairGraphWitnessData11_Definitions_003

section
namespace D1Bound5.PairGraphPrepared11
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared11.indexed_chunk06_checked :
    pairIndexedWitnessesPrefixBool smallPairA_11 smallPairB_11 anchorRoot
      (10^1100) smallPairClosure_11 64
      (witnesses.drop 384) (destinations.drop 384) = true := by sorry

end D1Bound5.PairGraphPrepared11
end
