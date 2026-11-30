-- Prove2me | Theorems.hex_74.hex_34.Thm_D1Bound5_PairGraphPrepared5_indexed_coverage_checked
-- name    : D1Bound5.PairGraphPrepared5.indexed_coverage_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:36:02.378338+00:00
-- url     : https://prove2.me/theorems/7434a4be-ebaf-4424-8f67-263f3ad93816
-- title:
--   Pair Graph Prepared5 — indexed coverage checked
-- statement:
--   Auxiliary result `PairGraphPrepared5.indexed_coverage_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure5Coverage.lean, lines 9-29, SHA-256 0aaa2d7ada192fdd32f641f50b6643c28bf90681f2f9f3bbc105b9aa512c9b30. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_e3.hex_4c.Def_D1Bound5_SmallPairGraphInputs5_Definitions_001
import Definitions.hex_4d.hex_5f.Def_D1Bound5_SmallPairGraphInputs5_Definitions_002
import Definitions.hex_28.hex_1b.Def_D1Bound5_SmallPairGraphWitnessData5_Definitions_001
import Definitions.hex_47.hex_c7.Def_D1Bound5_SmallPairGraphWitnessData5_Definitions_003

section
namespace D1Bound5.PairGraphPrepared5
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairGraphPrepared5.indexed_coverage_checked :
    decide (anchorRoot * anchorRoot = smallPairA_5 * smallPairB_5 + 1 ∧
      witnesses.map PairRootWitness.vertex = smallPairClosure_5) = true := by sorry

end D1Bound5.PairGraphPrepared5
end
