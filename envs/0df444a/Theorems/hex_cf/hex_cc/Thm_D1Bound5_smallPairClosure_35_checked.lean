-- Prove2me | Theorems.hex_cf.hex_cc.Thm_D1Bound5_smallPairClosure_35_checked
-- name    : D1Bound5.smallPairClosure_35_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:24:52.141269+00:00
-- url     : https://prove2.me/theorems/cfcc6839-c890-4952-8081-239c86602408
-- title:
--   Small Pair Closure 35 checked
-- statement:
--   Auxiliary result `smallPairClosure_35_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure35.lean, lines 74-78, SHA-256 22608355961fbffff98fd250386249b77e461b187afe41754d5d52c980214de5. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_3f.hex_7f.Def_D1Bound5_SmallPairGraphInputs35_Definitions_001
import Definitions.hex_31.hex_3c.Def_D1Bound5_SmallPairGraphInputs35_Definitions_002

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared35



theorem _root_.D1Bound5.smallPairClosure_35_checked :
    pairClosureBool smallPairA_35 smallPairB_35
      (10^1100) smallPairClosure_35 = true := by sorry

end D1Bound5
end
