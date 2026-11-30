-- Prove2me | Theorems.hex_cd.hex_1b.Thm_D1Bound5_PairGraphPrepared33_indexed_chunk04_checked
-- name    : D1Bound5.PairGraphPrepared33.indexed_chunk04_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:43:59.404248+00:00
-- url     : https://prove2.me/theorems/cd1b5c34-1205-4835-9d91-1613f8c928b2
-- title:
--   Indexed mutation-closure certificate for prepared pair 33
-- statement:
--   For prepared pair 33, the indexed closure certificate succeeds for at most `128` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Full original vertex list and both signs; only aligned row lists are sliced.
-- source:
--   D1Bound5/SmallPairGraphClosure33Chunk04.lean, lines 9-14, SHA-256 5688771bc1a5c2c11a9ff894b510163d1a7beb2b724dba88dab9c183bc87f2a1. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_d9.hex_ed.Def_D1Bound5_SmallPairGraphInputs33_Definitions_001
import Definitions.hex_63.hex_b8.Def_D1Bound5_SmallPairGraphWitnessData33_Definitions_001
import Definitions.hex_65.hex_24.Def_D1Bound5_SmallPairGraphWitnessData33_Definitions_003

section
namespace D1Bound5.PairGraphPrepared33
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared33.indexed_chunk04_checked :
    pairIndexedWitnessesPrefixBool smallPairA_33 smallPairB_33 anchorRoot
      (10^1100) smallPairClosure_33 128
      (witnesses.drop 512) (destinations.drop 512) = true := by sorry

end D1Bound5.PairGraphPrepared33
end
