-- Prove2me | Theorems.hex_92.hex_4f.Thm_UpperTheory_exists_isFlagOn_of_eigenvector_normal_subgroup
-- name    : UpperTheory.exists_isFlagOn_of_eigenvector_normal_subgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:51:41.360789+00:00
-- url     : https://prove2.me/theorems/924f9124-cf9f-5165-bdf7-76ddb7e81901
-- title:
--   Upper Theory: exists is Flag On of eigenvector normal subgroup
-- statement:
--   The Upper Theory construction uses the exists is Flag On of eigenvector normal subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsIsFlagOnOfEigenvectorNormalSubgroup.lean#L84-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsIsFlagOnOfEigenvectorNormalSubgroup.lean#L84-L115

import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_65.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsIsFlagOnOfEigenvectorNormalSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V

theorem UpperTheory.exists_isFlagOn_of_eigenvector_normal_subgroup :
    ∀ {Γ k : Type} [Group Γ] [Field k] (D I : Subgroup Γ) (W : Γ →* GL (Fin 2) k) (Ψ : Γ →* kˣ) (v : Fin 2 → k), (∀ d ∈ D, ∀ s ∈ I, d⁻¹ * s * d ∈ I) → v ≠ 0 → (∀ s ∈ I, (W s : Matrix (Fin 2) (Fin 2) k) *ᵥ v = (Ψ s : k) • v) → (∀ s ∈ I, (W s : Matrix (Fin 2) (Fin 2) k).det = 1) → (∃ s ∈ I, (Ψ s : k) ^ 2 ≠ 1) → ∃ κ : Fin 2 → ↥D →* kˣ, Af.IsFlagOn W D κ ∧ ∀ s : ↥D, (s : Γ) ∈ I → κ 0 s = Ψ s ∧ κ 1 s = (Ψ s)⁻¹ := by sorry
