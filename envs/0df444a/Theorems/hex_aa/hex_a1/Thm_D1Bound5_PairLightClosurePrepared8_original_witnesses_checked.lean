-- Prove2me | Theorems.hex_aa.hex_a1.Thm_D1Bound5_PairLightClosurePrepared8_original_witnesses_checked
-- name    : D1Bound5.PairLightClosurePrepared8.original_witnesses_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:32:55.145533+00:00
-- url     : https://prove2.me/theorems/aaa1aabd-cd31-494b-95e6-84339e7bf57c
-- title:
--   Pair Light Closure Prepared8 — original witnesses checked
-- statement:
--   Auxiliary result `PairLightClosurePrepared8.original_witnesses_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairPureClosureAdapter8.lean, lines 17-29, SHA-256 3bdeeb267dad5e6ae747054a1fe775e0b1f14526f88daae721a26c0e75387ef0. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_88.hex_36.Def_D1Bound5_SmallPairGraphInputs8_Definitions_001
import Definitions.hex_2d.hex_59.Def_D1Bound5_SmallPairGraphInputs8_Definitions_002
import Definitions.hex_80.hex_35.Def_D1Bound5_SmallPairGraphWitnessData8_Definitions_001
import Definitions.hex_6e.hex_f9.Def_D1Bound5_SmallPairGraphWitnessData8_Definitions_003

section
namespace D1Bound5.PairLightClosurePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0








theorem _root_.D1Bound5.PairLightClosurePrepared8.original_witnesses_checked :
    pairIndexedWitnessesCheckedBool smallPairA_8 smallPairB_8 PairGraphPrepared8.anchorRoot
      (10^1100) smallPairClosure_8 PairGraphPrepared8.witnesses PairGraphPrepared8.destinations = true := by sorry



end D1Bound5.PairLightClosurePrepared8
end
