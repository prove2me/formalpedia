-- Prove2me | Theorems.hex_60.hex_bf.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_uAction_slice
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_uAction_slice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:22:19.574908+00:00
-- url     : https://prove2.me/theorems/60bfd9d3-4504-5036-b92a-bf1bce368ca2
-- title:
--   Cuspidal Spectrum: exists u Action slice
-- statement:
--   The Cuspidal Spectrum construction uses the exists u Action slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L140-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsAreCuspForms.lean#L140-L166

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_uAction_slice {v : CuspL2 μ} (hs : (isExpLieAlgebra K n).IsSmoothVector (archRepT μ) v)
    {Φ : normOneGL K n → ℂ} (hΦc : Continuous Φ) {κ : archGroup K n → ℂ}
    (hκt : (isExpLieAlgebra K n).IsTestFunction κ) (hκv : (archRepT μ).integrated ν κ v = v)
    (hΦκ : ∀ y, Φ y = ∫ a, κ a * Φ (y * archP K n a) ∂ν) (u : UEnv K n) :
    ∃ γ : archGroup K n → ℂ, (isExpLieAlgebra K n).IsTestFunction γ ∧
      ((isExpLieAlgebra K n).uAction (archRepT μ) u ⟨v, hs⟩ : CuspL2 μ) =
        (archRepT μ).integrated ν γ v ∧
      ∀ y : normOneGL K n, ((isExpLieAlgebra K n).rightUAction (F := ℂ) u
          ⟨fun x => Φ (y * archP K n x), isSmoothFun_slice ν hΦc hκt hΦκ y⟩ : archGroup K n → ℂ) =
        fun x => ∫ a, Φ (y * archP K n (x * a)) * γ a ∂ν := by sorry
