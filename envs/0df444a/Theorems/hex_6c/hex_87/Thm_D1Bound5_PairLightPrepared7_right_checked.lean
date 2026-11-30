-- Prove2me | Theorems.hex_6c.hex_87.Thm_D1Bound5_PairLightPrepared7_right_checked
-- name    : D1Bound5.PairLightPrepared7.right_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:21:52.727029+00:00
-- url     : https://prove2.me/theorems/6c87bb2e-ec22-40c1-bb49-02e8921da3e9
-- title:
--   Pair Light Prepared7 — right checked
-- statement:
--   Auxiliary result `PairLightPrepared7.right_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly7.lean, lines 42-47, SHA-256 3330b68bf7724ac46a5fc6f17a0e8a8c79929dc9b37d5578ceafa6ff03ac1e0f. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9a.hex_15.Def_D1Bound5_PairBipartiteCheck_Definitions
import Definitions.hex_0b.hex_cc.Def_D1Bound5_SmallPairGraphInputs7_Definitions_003
import Definitions.hex_d7.hex_7d.Def_D1Bound5_SmallPairGraphInputs7_Definitions_004
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions

section
namespace D1Bound5.PairLightPrepared7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

















theorem _root_.D1Bound5.PairLightPrepared7.right_checked :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_7 PairGraphPrepared7.colors).2 = true := by sorry

end D1Bound5.PairLightPrepared7
end
