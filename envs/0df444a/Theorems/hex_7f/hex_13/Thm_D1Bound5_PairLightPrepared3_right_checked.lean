-- Prove2me | Theorems.hex_7f.hex_13.Thm_D1Bound5_PairLightPrepared3_right_checked
-- name    : D1Bound5.PairLightPrepared3.right_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:30:25.529136+00:00
-- url     : https://prove2.me/theorems/7f1318d0-f7ef-4e61-9a0d-18191f5db0df
-- title:
--   Pair Light Prepared3 — right checked
-- statement:
--   Auxiliary result `PairLightPrepared3.right_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly3.lean, lines 42-47, SHA-256 56edac3dc1067d6b0f3c0222e535e97bb79b045082fc27258c676fd28249c84d. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_c8.hex_d7.Def_D1Bound5_SmallPairGraphInputs3_Definitions_003
import Definitions.hex_fe.hex_33.Def_D1Bound5_SmallPairGraphInputs3_Definitions_004
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions

section
namespace D1Bound5.PairLightPrepared3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

















theorem _root_.D1Bound5.PairLightPrepared3.right_checked :
    pairIndependentBool smallPairSieve_0_1 (pairSplitByMask smallPairLarge_3 PairGraphPrepared3.colors).2 = true := by sorry

end D1Bound5.PairLightPrepared3
end
