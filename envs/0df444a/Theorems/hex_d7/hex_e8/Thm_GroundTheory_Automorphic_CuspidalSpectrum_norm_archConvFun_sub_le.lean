-- Prove2me | Theorems.hex_d7.hex_e8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_archConvFun_sub_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_archConvFun_sub_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:57.704654+00:00
-- url     : https://prove2.me/theorems/d7e832d6-ba7d-5e41-873d-85fb73a8c169
-- title:
--   Cuspidal Spectrum: norm arch Conv Fun sub le
-- statement:
--   The Cuspidal Spectrum construction uses the norm arch Conv Fun sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L227-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Smoothing.lean#L227-L252

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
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
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
variable {β : ArchMatrix K n → ℝ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_archConvFun_sub_le (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (hβ0 : ∀ A, 0 ≤ β A) (hβ1 : ∫ A : ArchUnits K n, β A ∂ν = 1) {V : Set (normOneGL K n)}
    (hV : ∀ A : ArchUnits K n, (A : ArchMatrix K n) ∈ tsupport β → archProj K n A ∈ V)
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ}
    (hg : ∀ a ∈ V, ∀ x, ‖g (a⁻¹ * x) - g x‖ ≤ ε) (x : normOneGL K n) :
    ‖archConvFun ν β g x - g x‖ ≤ ε := by sorry
