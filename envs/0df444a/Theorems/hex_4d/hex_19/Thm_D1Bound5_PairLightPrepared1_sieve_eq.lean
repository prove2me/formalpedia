-- Prove2me | Theorems.hex_4d.hex_19.Thm_D1Bound5_PairLightPrepared1_sieve_eq
-- name    : D1Bound5.PairLightPrepared1.sieve_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T01:44:56.504835+00:00
-- url     : https://prove2.me/theorems/4d1948f2-608e-4e32-949d-9cb89ee387f4
-- title:
--   Pair Light Prepared1 — sieve eq
-- statement:
--   Auxiliary result `PairLightPrepared1.sieve_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly1.lean, lines 10-11, SHA-256 aa4d0f7e0c25b110a19624502dedc5a05c11705261bb7992594a13587facbf72. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_93.hex_ac.Def_D1Bound5_SmallPairLightData1Left_Definitions_001
import Definitions.hex_32.hex_6f.Def_D1Bound5_SmallPairSieve_0_1_Definitions

section
namespace D1Bound5.PairLightPrepared1
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem _root_.D1Bound5.PairLightPrepared1.sieve_eq : sieve = smallPairSieve_0_1 := by sorry

















end D1Bound5.PairLightPrepared1
end
