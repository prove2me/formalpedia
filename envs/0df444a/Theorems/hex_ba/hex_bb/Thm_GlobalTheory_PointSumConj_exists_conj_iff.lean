-- Prove2me | Theorems.hex_ba.hex_bb.Thm_GlobalTheory_PointSumConj_exists_conj_iff
-- name    : GlobalTheory.PointSumConj.exists_conj_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:47:14.402207+00:00
-- url     : https://prove2.me/theorems/babb14fa-ce81-501d-988b-9c6ed7cf13b4
-- title:
--   Point Sum Conj: exists conj iff
-- statement:
--   The Point Sum Conj construction uses the exists conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzIsogenyClassPointSumConjData.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzIsogenyClassPointSumConjData.lean#L8-L15

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzIsogenyClassPointSumConjData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.PointSumConj

theorem GlobalTheory.PointSumConj.exists_conj_iff {G : Type} [Group G] (K : Subgroup G) (a m : G) :
    (∃ k ∈ K, a * k * a⁻¹ = m) ↔ a⁻¹ * m * a ∈ K := by sorry
