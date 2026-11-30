-- Prove2me | Theorems.hex_b1.hex_98.Thm_P2M_GlobalTheory_T_exists_const_substitution_of_holomorphic_families__ef6c259a6b7d
-- name    : P2M_GlobalTheory_T_exists_const_substitution_of_holomorphic_families__ef6c259a6b7d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:51:41.994531+00:00
-- url     : https://prove2.me/theorems/b198ed6a-d29f-4f20-bd55-59f37a7ca715
-- title:
--   P2 M Global Theory T exists const substitution of holomorphic families  ef6c259a6b7d: P2 M Global Theory T exists const substitution of holomorphic families  ef6c259a6b7d
-- statement:
--   The P2 M Global Theory T exists const substitution of holomorphic families  ef6c259a6b7d construction uses the P2 M Global Theory T exists const substitution of holomorphic families  ef6c259a6b7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstSubstitutionOfHolomorphicFamiliesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstSubstitutionOfHolomorphicFamiliesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstSubstitutionOfHolomorphicFamilies
import Mathlib
import Definitions.hex_97.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstSubstitutionOfHolomorphicFamiliesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_const_substitution_of_holomorphic_families__ef6c259a6b7d : ∀ (L D : Type) [Countable D] (g : ℕ) (act : D → L → L) (U : Set ℂ) (s s' : ℂ → L → Fin g → ℂ), IsOpen U → IsPreconnected U → U.Nonempty → (∀ a, DifferentiableOn ℂ (fun w => s w a) U) → (∀ a, DifferentiableOn ℂ (fun w => s' w a) U) → (∀ w ∈ U, ∃ δ, ∀ a, s' w a = s w (act δ a)) → ∃ δ, ∀ w ∈ U, ∀ a, s' w a = s w (act δ a) := by sorry

alias «GlobalTheory».«T».«exists_const_substitution_of_holomorphic_families'» := P2M_GlobalTheory_T_exists_const_substitution_of_holomorphic_families__ef6c259a6b7d
