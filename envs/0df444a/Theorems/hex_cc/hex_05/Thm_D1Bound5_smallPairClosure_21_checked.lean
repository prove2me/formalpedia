-- Prove2me | Theorems.hex_cc.hex_05.Thm_D1Bound5_smallPairClosure_21_checked
-- name    : D1Bound5.smallPairClosure_21_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:24:53.890237+00:00
-- url     : https://prove2.me/theorems/cc058a39-3ea4-497b-922f-18c957c1bc31
-- title:
--   Small Pair Closure 21 checked
-- statement:
--   Auxiliary result `smallPairClosure_21_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure21.lean, lines 13-17, SHA-256 3308a28c6ef6906103c8c2e3945b27da971742a9327933afa6b54840e277111b. Project: https://github.com/tomislav-math/d1-bound5-lean

import Init
import Mathlib.Algebra.Order.Ring.Abs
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
import Definitions.hex_8a.hex_f5.Def_D1Bound5_SmallPairGraphInputs21_Definitions_001
import Definitions.hex_21.hex_b4.Def_D1Bound5_SmallPairGraphInputs21_Definitions_002

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared21



theorem _root_.D1Bound5.smallPairClosure_21_checked :
    pairClosureBool smallPairA_21 smallPairB_21
      (10^1100) smallPairClosure_21 = true := by sorry

end D1Bound5
end
