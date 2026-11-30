-- Prove2me | Theorems.hex_a8.hex_83.Thm_GlobalTheory_SchurOrthOnSubgroup_setIntegral_subgroup_mul_left
-- name    : GlobalTheory.SchurOrthOnSubgroup.setIntegral_subgroup_mul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:33.34991+00:00
-- url     : https://prove2.me/theorems/a88342bc-6f44-42a0-a0c5-fd2f6e4b4b90
-- title:
--   Schur Orth On Subgroup: set Integral subgroup mul left
-- statement:
--   The Schur Orth On Subgroup construction uses the set Integral subgroup mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalitySubgroupMeasureOne.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SchurOrthogonalitySubgroupMeasureOne.lean#L7-L19

import Mathlib
import Definitions.hex_c5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalitySubgroupMeasureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SchurOrthOnSubgroup

theorem GlobalTheory.SchurOrthOnSubgroup.setIntegral_subgroup_mul_left {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (ν : Measure G) [ν.IsMulLeftInvariant] (Ω : Subgroup G) (hΩ : MeasurableSet (Ω : Set G))
    (f : G → ℂ) {h : G} (hh : h ∈ Ω) :
    ∫ g in (Ω : Set G), f (h * g) ∂ν = ∫ g in (Ω : Set G), f g ∂ν := by sorry
