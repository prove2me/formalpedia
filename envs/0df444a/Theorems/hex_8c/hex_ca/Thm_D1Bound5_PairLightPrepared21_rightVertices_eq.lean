-- Prove2me | Theorems.hex_8c.hex_ca.Thm_D1Bound5_PairLightPrepared21_rightVertices_eq
-- name    : D1Bound5.PairLightPrepared21.rightVertices_eq
-- status  : Proved
-- author  : @tp
-- created : 2026-10-24T02:14:20.954182+00:00
-- url     : https://prove2.me/theorems/8ccad731-7517-4458-ade7-c6486cf506d9
-- title:
--   Pair Light Prepared21 — right Vertices eq
-- statement:
--   Auxiliary result `PairLightPrepared21.rightVertices_eq` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/SmallPairLightAssembly21.lean, lines 31-33, SHA-256 d0ca2f84556f020d1c9db6187a48573f87857819e7c7ebd49a60cf1ab9e33cae. Project: https://github.com/tomislav-math/d1-bound5-lean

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
import Definitions.hex_11.hex_23.Def_D1Bound5_PairLightArithmeticBridge_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_14.hex_07.Def_D1Bound5_SmallPairGraphInputs21_Definitions_003
import Definitions.hex_e7.hex_0c.Def_D1Bound5_SmallPairGraphInputs21_Definitions_004
import Definitions.hex_25.hex_d4.Def_D1Bound5_SmallPairLightData21RightVertices_Definitions

section
namespace D1Bound5.PairLightPrepared21
set_option maxRecDepth 100000
set_option maxHeartbeats 0











theorem _root_.D1Bound5.PairLightPrepared21.rightVertices_eq :
    rightVertices = (pairSplitByMask smallPairLarge_21 PairGraphPrepared21.colors).2.map pairLightCoordinates := by sorry







end D1Bound5.PairLightPrepared21
end
