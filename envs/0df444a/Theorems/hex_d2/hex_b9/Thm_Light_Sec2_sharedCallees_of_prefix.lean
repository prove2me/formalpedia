-- Prove2me | Theorems.hex_d2.hex_b9.Thm_Light_Sec2_sharedCallees_of_prefix
-- name    : Light.Sec2.sharedCallees_of_prefix
-- status  : Proved
-- author  : @wurtle
-- created : 2026-10-06T09:25:46.781347+00:00
-- url     : https://prove2.me/theorems/d2b94669-119b-4b24-8f66-a700def6c7dd
-- title:
--   The concrete matrix program supplies every shared-stage library contract
-- statement:
--   For every program tail $R$ and every execution-limit record satisfying the standard limits, the concrete matrix program followed by $R$ satisfies all nine shared-preprocessing library contracts, with common cost constant
--
--   $$c_{\mathrm{Shared5}}=2000.$$
--
--   The contracts cover powers, binomial coefficients, square roots, coefficient initialization, subset masks, band/block counters, digit tables, and left and right band encoding. Appending procedures preserves these contracts because the required routines retain their fixed positions.
--
--   References:
--
--   1. [Source formalization](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/ThreeSumApsp/Programs/Sec2/Theorem5/Program.lean#L62-L75).
-- source:
--   https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/ThreeSumApsp/Programs/Sec2/Theorem5/Program.lean#L62-L75

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_3e.hex_3e.Def_APSPSource_PaperStatements
import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_0f.hex_0f.Def_APSPSource_ThreeSumApsp_Lang_Logic
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_c7.hex_e5.Def_APSPSource_ThreeSumApsp_Lang_Syntax
import Definitions.hex_75.hex_5b.Def_APSPSource_ThreeSumApsp_Programs_Sec2_Theorem5_Places
import Definitions.hex_42.hex_cf.Def_APSPSource_ThreeSumApsp_Sec2_Lemma10
import Definitions.hex_21.hex_9e.Def_APSPSource_ThreeSumApsp_Sec2_Lemma7_8
import Definitions.hex_38.hex_3d.Def_APSPSource_ThreeSumApsp_Sec2_Levels
import Definitions.hex_b6.hex_c8.Def_APSPSource_ThreeSumApsp_Sec2_Tiling_Definitions
import Definitions.hex_b5.hex_38.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Alphabets
import Definitions.hex_9e.hex_17.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Arrays
import Definitions.hex_70.hex_44.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Counters
import Definitions.hex_c2.hex_ce.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Layout
import Definitions.hex_59.hex_a8.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_SubsetTable
import Definitions.hex_5c.hex_45.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Subsets
import Definitions.hex_db.hex_8b.Def_APSPSource_ThreeSumApsp_Util_Digits
import Definitions.hex_2e.hex_af.Def_APSPSource_ThreeSumApsp_Util_Index
import Definitions.hex_db.hex_c2.Def_APSPSource_ThreeSumApsp_Util_Weave
import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Bool.Count
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Notation
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace ThreeSumApsp
end ThreeSumApsp
namespace ThreeSumApsp.Spec
end ThreeSumApsp.Spec
namespace ThreeSumApsp.Spec.Subsets
end ThreeSumApsp.Spec.Subsets
namespace ThreeSumApsp.WordRam
end ThreeSumApsp.WordRam

theorem Light.Sec2.sharedCallees_of_prefix : ∀ (R : Light.Program) (lim : Light.Limits),
  Light.Std lim →
    Light.Sec2.SharedCallees lim
      (@HAppend.hAppend.{0, 0, 0} Light.Program Light.Program Light.Program
        (@instHAppendOfAppend.{0} Light.Program (@List.instAppend.{0} Light.Stmt)) Light.Sec2.program5 R)
      Light.Sec2.cShared5 := by
  sorry
