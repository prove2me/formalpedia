-- Prove2me | Theorems.hex_68.hex_32.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_forall_norm_sub_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_forall_norm_sub_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:09.309704+00:00
-- url     : https://prove2.me/theorems/683229f1-214b-59af-a3c4-5bace5483d3a
-- title:
--   Cuspidal Spectrum: exists forall norm sub le
-- statement:
--   The Cuspidal Spectrum construction uses the exists forall norm sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SmoothingFinite.lean#L21-L36

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_forall_norm_sub_le (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ V ∈ 𝓝 (1 : normOneGL K n), ∀ a ∈ V, ∀ x, ‖g (a⁻¹ * x) - g x‖ ≤ ε := by sorry
