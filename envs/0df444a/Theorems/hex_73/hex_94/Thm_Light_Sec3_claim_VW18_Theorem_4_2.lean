-- Prove2me | Theorems.hex_73.hex_94.Thm_Light_Sec3_claim_VW18_Theorem_4_2
-- name    : Light.Sec3.claim_VW18_Theorem_4_2
-- status  : Proved
-- author  : @wurtle
-- created : 2026-10-06T09:39:16.956752+00:00
-- url     : https://prove2.me/theorems/73940cd4-aa2a-4d0e-9b97-9d07452c3a6f
-- title:
--   Min-plus multiplication from Negative Triangle in the deterministic program model
-- statement:
--   In the formalized deterministic program model, there is a constant $C\ge0$ such that every Negative Triangle running time $T$ satisfying `GoodTime` yields a solver for the min-plus product of two $n\times n$ matrices. Its running time $T_{\min+}$ satisfies $$T_{\min+}(n,U)\le C n^2 T(\lceil n^{1/3}\rceil,18U)\log(\max(U,2))$$ for $n\ge1$ and $U\ge1$. `GoodTime` includes the input-writing lower bound $T(s,U)\ge s^2(1+\log(\max(U,2)))$ and monotonicity of $T(s,U)/s$ in positive integer $s$. This is the source formulation of [VW18, Theorem 4.2]. Its weight factor is existentially quantified; the source proof supplies $18$ for the bound above.
--
--   References:
--
--   1. [Source proof and program contract](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem21b/MinPlus/TimeBound.lean#L267-L299).
-- source:
--   https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem21b/MinPlus/TimeBound.lean#L267-L299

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
import Definitions.hex_63.hex_c3.Def_APSPSource_ThreeSumApsp_Lang_WordSize
import Definitions.hex_43.hex_16.Def_APSPSource_ThreeSumApsp_Sec3_Parameters
import Definitions.hex_65.hex_6f.Def_APSPSource_ThreeSumApsp_Spec_Sec3_Problems
import Definitions.hex_b6.hex_79.Def_APSPSource_ThreeSumApsp_Spec_Sec3_Theorem21b_AllPairs
import Definitions.hex_50.hex_51.Def_APSPSource_ThreeSumApsp_Spec_Sec3_Theorem21b_BitSearch
import Definitions.hex_2f.hex_da.Def_APSPSource_ThreeSumApsp_Spec_Sec3_Theorem21b_FindNegativeTriangle
import Definitions.hex_9d.hex_13.Def_APSPSource_ThreeSumApsp_TimeClaims_Sec3_Definitions
import Definitions.hex_66.hex_06.Def_APSPSource_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_fb.hex_24.Def_APSPSource_ThreeSumApsp_Util_Asymptotics_Scale
import Definitions.hex_45.hex_39.Def_APSPSource_ThreeSumApsp_Util_Ceil
import Definitions.hex_3f.hex_f5.Def_APSPSource_ThreeSumApsp_Util_Flag
import Definitions.hex_2e.hex_af.Def_APSPSource_ThreeSumApsp_Util_Index
import Definitions.hex_a3.hex_9a.Def_APSPSource_ThreeSumApsp_Util_List
import Definitions.hex_d7.hex_3d.Def_APSPSource_ThreeSumApsp_Util_Log
import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Notation
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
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
namespace ThreeSumApsp.WordRam
end ThreeSumApsp.WordRam

theorem Light.Sec3.claim_VW18_Theorem_4_2 : ThreeSumApsp.Claim.VW18_Theorem_4_2 Light.lightModel := by
  sorry
