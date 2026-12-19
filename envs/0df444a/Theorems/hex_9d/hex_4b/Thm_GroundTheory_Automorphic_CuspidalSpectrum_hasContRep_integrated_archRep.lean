-- Prove2me | Theorems.hex_9d.hex_4b.Thm_GroundTheory_Automorphic_CuspidalSpectrum_hasContRep_integrated_archRep
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.hasContRep_integrated_archRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:25:19.109948+00:00
-- url     : https://prove2.me/theorems/9d4becea-50a8-52e9-b0f2-b0e0793678ac
-- title:
--   Cuspidal Spectrum: has Cont Rep integrated arch Rep
-- statement:
--   The Cuspidal Spectrum construction uses the has Cont Rep integrated arch Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContRep.lean#L121-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContRep.lean#L121-L232

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}
variable (μ)
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
set_option maxHeartbeats 1000000

theorem GroundTheory.Automorphic.CuspidalSpectrum.hasContRep_integrated_archRep {w : cuspidalL2 μ} {W : normOneGL K n → ℂ}
    (hW : IsContRep μ (w : Lp ℂ 2 (quotientMeasure Γ₁ μ)) W) {C : ℝ} (hWb : ∀ y, ‖W y‖ ≤ C)
    {γ : archGroup K n → ℂ} (hγ : Continuous γ) (hγc : HasCompactSupport γ) :
    IsContRep μ (((archRep μ).integrated ν γ w : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ))
      (fun y => ∫ a, γ a * W (y * archP K n a) ∂ν) := by sorry
