-- Prove2me | Theorems.hex_59.hex_a9.Thm_GlobalTheory_T_maximal_isotropic_lift_mod_ideal
-- name    : GlobalTheory.T.maximal_isotropic_lift_mod_ideal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:35:37.433725+00:00
-- url     : https://prove2.me/theorems/59a97a68-74af-402c-952f-99e54eafafb7
-- title:
--   T: maximal isotropic lift mod ideal
-- statement:
--   The T construction uses the maximal isotropic lift mod ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIsotropicLiftModIdealStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIsotropicLiftModIdealStatement.lean#L5-L6

import Mathlib
import Definitions.hex_d0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIsotropicLiftModIdeal
import Mathlib
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIsotropicLiftModIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.maximal_isotropic_lift_mod_ideal : ∀ (R : Type) [CommRing R] (I : Ideal R) (D : Type) [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D] (φ : D →ₗ[R] D →ₗ[R] R), I ^ 2 = ⊥ → IsUnit (2 : R) → (∀ x y, φ x y = -φ y x) → (∀ l : D →ₗ[R] R, ∃ z, ∀ x, l x - φ x z ∈ I) → ∀ F N : Submodule R D, IsCompl F N → (∀ x ∈ F, ∀ y ∈ F, φ x y ∈ I) → ∃ E N' : Submodule R D, IsCompl E N' ∧ (∀ x ∈ E, ∀ y ∈ E, φ x y = 0) ∧ E ⊔ I • (⊤ : Submodule R D) = F ⊔ I • (⊤ : Submodule R D) := by sorry
