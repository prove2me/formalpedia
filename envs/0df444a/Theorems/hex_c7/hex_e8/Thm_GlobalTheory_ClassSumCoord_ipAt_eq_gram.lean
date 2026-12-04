-- Prove2me | Theorems.hex_c7.hex_e8.Thm_GlobalTheory_ClassSumCoord_ipAt_eq_gram
-- name    : GlobalTheory.ClassSumCoord.ipAt_eq_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:22:57.784354+00:00
-- url     : https://prove2.me/theorems/c7e8413c-ed60-5956-8500-de26ba244ad5
-- title:
--   Class Sum Coord: ip At eq gram
-- statement:
--   The Class Sum Coord construction uses the ip At eq gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumMetricEqGramAtInfinitePlace.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumMetricEqGramAtInfinitePlace.lean#L13-L22

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
open Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.ClassSumCoord

theorem GlobalTheory.ClassSumCoord.ipAt_eq_gram : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] (T : Formalism.L2.Col.GSD K) (h : T.Ok), T.Rat → ∀ (v : InfinitePlace K) (φ : T.EqFun), T.ipAt h v φ.1 φ.1 = star (fun i => v.embedding ((T.toCSD h).basis.equivFun (T.res h φ) i)) ⬝ᵥ ((T.toCSD h).H.map v.embedding *ᵥ fun i => v.embedding ((T.toCSD h).basis.equivFun (T.res h φ) i)) := by sorry
