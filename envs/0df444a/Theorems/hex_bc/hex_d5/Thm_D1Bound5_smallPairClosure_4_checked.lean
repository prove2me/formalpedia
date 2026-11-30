-- Prove2me | Theorems.hex_bc.hex_d5.Thm_D1Bound5_smallPairClosure_4_checked
-- name    : D1Bound5.smallPairClosure_4_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:23:09.862245+00:00
-- url     : https://prove2.me/theorems/bcd57379-c569-475a-bd4e-8a8494a77f94
-- title:
--   Small Pair Closure 4 checked
-- statement:
--   Auxiliary result `smallPairClosure_4_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure4.lean, lines 13-17, SHA-256 a44f4fa9e85bda15dcb3d4f995f80f241951da4cbd83f29be680910e5644d139. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_41.hex_bf.Def_D1Bound5_SmallPairGraphInputs4_Definitions_001
import Definitions.hex_f2.hex_a5.Def_D1Bound5_SmallPairGraphInputs4_Definitions_002

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared4



theorem _root_.D1Bound5.smallPairClosure_4_checked :
    pairClosureBool smallPairA_4 smallPairB_4
      (10^1100) smallPairClosure_4 = true := by sorry

end D1Bound5
end
