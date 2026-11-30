-- Prove2me | Theorems.hex_d1.hex_72.Thm_D1Bound5_PairGraphPrepared17_indexed_checked
-- name    : D1Bound5.PairGraphPrepared17.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:04:37.365269+00:00
-- url     : https://prove2.me/theorems/d172921a-a71e-4eac-87a8-eb51b15ba922
-- title:
--   Pair Graph Prepared17 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared17.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure17.lean, lines 15-72, SHA-256 4840fd17cd892930435cec68826aef54d98a8a9821927e698f129eb7ac737f0c. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_db.hex_33.Def_D1Bound5_SmallPairGraphInputs17_Definitions_001
import Definitions.hex_96.hex_fb.Def_D1Bound5_SmallPairGraphWitnessData17_Definitions_001
import Definitions.hex_f1.hex_b1.Def_D1Bound5_SmallPairGraphWitnessData17_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared17

theorem _root_.D1Bound5.PairGraphPrepared17.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_17 smallPairB_17 anchorRoot
      (10^1100) smallPairClosure_17 witnesses destinations = true := by sorry



end D1Bound5
end
