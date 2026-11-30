-- Prove2me | Theorems.hex_68.hex_be.Thm_D1Bound5_PairGraphPrepared16_indexed_checked
-- name    : D1Bound5.PairGraphPrepared16.indexed_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:06:40.815571+00:00
-- url     : https://prove2.me/theorems/68beba35-e67e-44d0-b37a-3e5260b0ca4b
-- title:
--   Pair Graph Prepared16 — indexed checked
-- statement:
--   Auxiliary result `PairGraphPrepared16.indexed_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphClosure16.lean, lines 10-13, SHA-256 e51e8f3f7dbc61120f11289c75d41b1c8c3e288c304655a307682772ef02795a. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_18.hex_97.Def_D1Bound5_SmallPairGraphInputs16_Definitions_001
import Definitions.hex_ce.hex_51.Def_D1Bound5_SmallPairGraphWitnessData16_Definitions_001
import Definitions.hex_b8.hex_d9.Def_D1Bound5_SmallPairGraphWitnessData16_Definitions_003

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared16

theorem _root_.D1Bound5.PairGraphPrepared16.indexed_checked :
    pairClosureIndexedWitnessBool smallPairA_16 smallPairB_16 anchorRoot
      (10^1100) smallPairClosure_16 witnesses destinations = true := by sorry



end D1Bound5
end
