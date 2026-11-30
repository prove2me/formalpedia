-- Prove2me | Theorems.hex_95.hex_41.Thm_GlobalTheory_finite_inter_of_discrete_submodule
-- name    : GlobalTheory.finite_inter_of_discrete_submodule
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:35.02766+00:00
-- url     : https://prove2.me/theorems/954182b5-0dc2-557e-9746-ad1cb8b609b5
-- title:
--   Global Theory: finite inter of discrete submodule
-- statement:
--   The Global Theory construction uses the finite inter of discrete submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLe.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteQuotientOfIsLatLe.lean#L10-L21

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.finite_inter_of_discrete_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M' : Submodule ℤ E) [hM : DiscreteTopology M']
    {K : Set E} (hK : Bornology.IsBounded K) : {x : M' | (x : E) ∈ K}.Finite := by sorry
