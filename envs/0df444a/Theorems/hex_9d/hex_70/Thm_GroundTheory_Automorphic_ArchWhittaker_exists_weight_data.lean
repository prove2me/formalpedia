-- Prove2me | Theorems.hex_9d.hex_70.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_weight_data
-- name    : GroundTheory.Automorphic.ArchWhittaker.exists_weight_data
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:21.736654+00:00
-- url     : https://prove2.me/theorems/9d707b40-97b3-51a1-95d5-00e5a72c8b44
-- title:
--   Arch Whittaker: exists weight data
-- statement:
--   The Arch Whittaker construction uses the exists weight data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L82-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L82-L172

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}

theorem GroundTheory.Automorphic.ArchWhittaker.exists_weight_data (hσ : σ.IsIrreducible) {ψ : ℝ → ℂ} {θ : ℝ} (hθ : θ ≠ 0)
    (hψ : HasDerivAt ψ (I * θ) 0) :
    ∃ (j : ℤ) (v v' : H), IsSm σ v ∧ v ∈ weightSpace σ j ∧ v ≠ 0 ∧
      IsSm σ v' ∧ v' ∈ weightSpace σ (-j) ∧ v' ≠ 0 ∧
      ∀ l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ, hGL2.IsSmoothContinuous (πσ σ) l →
        IsWhit σ ψ l → (∀ t, Wt σ l v t = 0) → ∀ t, Wt σ l v' t = 0 := by sorry
