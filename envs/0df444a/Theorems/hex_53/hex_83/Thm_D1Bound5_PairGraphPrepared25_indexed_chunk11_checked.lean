-- Prove2me | Theorems.hex_53.hex_83.Thm_D1Bound5_PairGraphPrepared25_indexed_chunk11_checked
-- name    : D1Bound5.PairGraphPrepared25.indexed_chunk11_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:46:17.682147+00:00
-- url     : https://prove2.me/theorems/538367be-cf22-4d06-9716-c69b9a703c60
-- title:
--   Indexed mutation-closure certificate for prepared pair 25
-- statement:
--   For prepared pair 25, the indexed closure certificate succeeds for at most `58` supplied witness rows. For each row, the two supplied square roots are checked and both signed mutations are verified either by an exact lookup in the complete original vertex list or by a norm strictly exceeding `(10^1100)`. Both mutation signs use the complete original destination vertex list.
-- source:
--   D1Bound5/SmallPairGraphClosure25Chunk11.lean, lines 9-14, SHA-256 d95d99c9c85da4bb63f77d87dc4c5b9917e6d5bfd8f60e6d7c5d7af76724ab8d. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_fd.hex_7a.Def_D1Bound5_SmallPairGraphInputs25_Definitions_001
import Definitions.hex_25.hex_89.Def_D1Bound5_SmallPairGraphInputs25_Definitions_002
import Definitions.hex_e1.hex_5f.Def_D1Bound5_SmallPairGraphWitnessData25_Definitions_001
import Definitions.hex_60.hex_49.Def_D1Bound5_SmallPairGraphWitnessData25_Definitions_003

section
namespace D1Bound5.PairGraphPrepared25
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0


theorem _root_.D1Bound5.PairGraphPrepared25.indexed_chunk11_checked :
    pairIndexedWitnessesPrefixBool smallPairA_25 smallPairB_25 anchorRoot
      (10^1100) smallPairClosure_25 58
      (witnesses.drop 704) (destinations.drop 704) = true := by sorry

end D1Bound5.PairGraphPrepared25
end
