-- Prove2me | Theorems.hex_75.hex_b5.Thm_D1Bound5_PairGraphPrepared33_indexed_coverage_checked
-- name    : D1Bound5.PairGraphPrepared33.indexed_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:33:10.931225+00:00
-- url     : https://prove2.me/theorems/75b58a6c-781a-42f4-8ac5-b56f030c2488
-- title:
--   Pair Graph Prepared33 — indexed coverage checked
-- statement:
--   Auxiliary result `PairGraphPrepared33.indexed_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure33Coverage.lean, lines 9-29, SHA-256 bd10abcbcb8b3652c7cc692c2786f2dda353af12b14c140bba660a499605c4f0. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_d9.hex_ed.Def_D1Bound5_SmallPairGraphInputs33_Definitions_001
import Definitions.hex_63.hex_b8.Def_D1Bound5_SmallPairGraphWitnessData33_Definitions_001
import Definitions.hex_65.hex_24.Def_D1Bound5_SmallPairGraphWitnessData33_Definitions_003

section
namespace D1Bound5.PairGraphPrepared33
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairGraphPrepared33.indexed_coverage_checked :
    decide (anchorRoot * anchorRoot = smallPairA_33 * smallPairB_33 + 1 ∧
      witnesses.map PairRootWitness.vertex = smallPairClosure_33) = true := by sorry

end D1Bound5.PairGraphPrepared33
end
