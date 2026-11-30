-- Prove2me | Theorems.hex_9e.hex_28.Thm_D1Bound5_PairGraphPrepared30_indexed_coverage_checked
-- name    : D1Bound5.PairGraphPrepared30.indexed_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:08:14.977575+00:00
-- url     : https://prove2.me/theorems/9e28fa00-a093-4f02-944e-79baa38238d5
-- title:
--   Pair Graph Prepared30 — indexed coverage checked
-- statement:
--   Auxiliary result `PairGraphPrepared30.indexed_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure30Coverage.lean, lines 9-29, SHA-256 b470abdcdcca3715e999c671456df18cfc67e80d599562500ceac0825a5878fd. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_61.hex_38.Def_D1Bound5_SmallPairGraphInputs30_Definitions_001
import Definitions.hex_3a.hex_df.Def_D1Bound5_SmallPairGraphInputs30_Definitions_002
import Definitions.hex_16.hex_c8.Def_D1Bound5_SmallPairGraphWitnessData30_Definitions_001
import Definitions.hex_b5.hex_c0.Def_D1Bound5_SmallPairGraphWitnessData30_Definitions_003

section
namespace D1Bound5.PairGraphPrepared30
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairGraphPrepared30.indexed_coverage_checked :
    decide (anchorRoot * anchorRoot = smallPairA_30 * smallPairB_30 + 1 ∧
      witnesses.map PairRootWitness.vertex = smallPairClosure_30) = true := by sorry

end D1Bound5.PairGraphPrepared30
end
