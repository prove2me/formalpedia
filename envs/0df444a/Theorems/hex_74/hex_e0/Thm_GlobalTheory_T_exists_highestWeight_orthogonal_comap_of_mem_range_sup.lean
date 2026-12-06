-- Prove2me | Theorems.hex_74.hex_e0.Thm_GlobalTheory_T_exists_highestWeight_orthogonal_comap_of_mem_range_sup
-- name    : GlobalTheory.T.exists_highestWeight_orthogonal_comap_of_mem_range_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:30:23.224761+00:00
-- url     : https://prove2.me/theorems/74e00ca3-1f58-5381-8e87-622fa610f579
-- title:
--   T: exists highest Weight orthogonal comap of mem range sup
-- statement:
--   The T construction uses the exists highest Weight orthogonal comap of mem range sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightInRangePlusSubmoduleStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightInRangePlusSubmoduleStatement.lean#L6-L12

import Mathlib
import Definitions.hex_07.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightInRangePlusSubmodule
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_3f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightInRangePlusSubmoduleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_highestWeight_orthogonal_comap_of_mem_range_sup : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (φ : W →ₗ[ℂ] V) (F : Submodule ℂ V) (Λ : Ix R S → ℚ) (w : V),
    IsUnitary actW B → KStable act F → (∀ Z, IsKC Z → ∀ x, φ (actW Z x) = act Z (φ x)) →
    w ∈ LinearMap.range φ ⊔ F → w ∈ hwSub act Λ → w ∉ F →
    ∃ Ψ ∈ (F.comap φ).orthogonalBilin B, Ψ ≠ 0 ∧ Ψ ∈ hwSub actW Λ := by sorry
