-- Prove2me | Theorems.hex_9c.hex_b9.Thm_D1Bound5_PairLightPrepared29_right_checked
-- name    : D1Bound5.PairLightPrepared29.right_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:29:54.722014+00:00
-- url     : https://prove2.me/theorems/9cb902ed-11ac-4d3d-934f-38e561f2e272
-- title:
--   Pair Light Prepared29 — right checked
-- statement:
--   Auxiliary result `PairLightPrepared29.right_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly29.lean, lines 42-47, SHA-256 dbacc8a2310d456f91b493fad40c48e58201b13c3a10f48ba7591cc4e9cbc81f. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_58.hex_25.Def_D1Bound5_SmallPairGraphInputs29_Definitions_003
import Definitions.hex_42.hex_f7.Def_D1Bound5_SmallPairGraphInputs29_Definitions_004
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions

section
namespace D1Bound5.PairLightPrepared29
set_option maxRecDepth 100000
set_option maxHeartbeats 0

















theorem _root_.D1Bound5.PairLightPrepared29.right_checked :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_29 PairGraphPrepared29.colors).2 = true := by sorry

end D1Bound5.PairLightPrepared29
end
