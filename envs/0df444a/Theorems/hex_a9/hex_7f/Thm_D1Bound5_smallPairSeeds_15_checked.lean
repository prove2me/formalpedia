-- Prove2me | Theorems.hex_a9.hex_7f.Thm_D1Bound5_smallPairSeeds_15_checked
-- name    : D1Bound5.smallPairSeeds_15_checked
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:28:40.119627+00:00
-- url     : https://prove2.me/theorems/a97fe617-aa74-4313-abfb-0037d4cd27a4
-- title:
--   Small Pair Seeds 15 checked
-- statement:
--   Auxiliary result `smallPairSeeds_15_checked` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairGraphArithmetic15.lean, lines 8-11, SHA-256 27956ff83c44edcf021124046f7b22ee8393f7d95ac6d4f44c943afd05ced6a4. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_a3.hex_06.Def_D1Bound5_PairSeedDisks_Definitions
import Definitions.hex_70.hex_ae.Def_D1Bound5_SmallPairGraphInputs15_Definitions_001
import Definitions.hex_4d.hex_93.Def_D1Bound5_SmallPairGraphInputs15_Definitions_002

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.smallPairSeeds_15_checked :
    pairSeedsCoveredBool smallPairA_15 smallPairB_15
      seedRootDisk_0_2 smallPairClosure_15 = true := by sorry





end D1Bound5
end
