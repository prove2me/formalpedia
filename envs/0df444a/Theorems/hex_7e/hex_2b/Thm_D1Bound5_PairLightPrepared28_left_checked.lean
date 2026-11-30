-- Prove2me | Theorems.hex_7e.hex_2b.Thm_D1Bound5_PairLightPrepared28_left_checked
-- name    : D1Bound5.PairLightPrepared28.left_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:32:21.33271+00:00
-- url     : https://prove2.me/theorems/7e2b8f91-13a3-4b20-b366-0dba6b84dfd3
-- title:
--   Pair Light Prepared28 — left checked
-- statement:
--   Auxiliary result `PairLightPrepared28.left_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly28.lean, lines 24-29, SHA-256 038ff5513e7380b36156079e3ecb18c87f4a6ecd0685bc242cf25700102dbbcb. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_2d.hex_c0.Def_D1Bound5_SmallPairGraphInputs28_Definitions_003
import Definitions.hex_f8.hex_25.Def_D1Bound5_SmallPairGraphInputs28_Definitions_004
import Definitions.hex_c9.hex_c3.Def_D1Bound5_SmallPairSieve_1_1_Definitions

section
namespace D1Bound5.PairLightPrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0









theorem _root_.D1Bound5.PairLightPrepared28.left_checked :
    pairIndependentBool smallPairSieve_1_1 (pairSplitByMask smallPairLarge_28 PairGraphPrepared28.colors).1 = true := by sorry









end D1Bound5.PairLightPrepared28
end
