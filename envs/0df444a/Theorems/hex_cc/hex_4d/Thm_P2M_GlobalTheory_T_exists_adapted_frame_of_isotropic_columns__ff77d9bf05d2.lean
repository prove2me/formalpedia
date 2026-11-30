-- Prove2me | Theorems.hex_cc.hex_4d.Thm_P2M_GlobalTheory_T_exists_adapted_frame_of_isotropic_columns__ff77d9bf05d2
-- name    : P2M_GlobalTheory_T_exists_adapted_frame_of_isotropic_columns__ff77d9bf05d2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:56:19.133404+00:00
-- url     : https://prove2.me/theorems/cc4dac08-0668-4261-83da-8c1d8ce9eaea
-- title:
--   P2 M Global Theory T exists adapted frame of isotropic columns  ff77d9bf05d2: P2 M Global Theory T exists adapted frame of isotropic columns  ff77d9bf05d2
-- statement:
--   The P2 M Global Theory T exists adapted frame of isotropic columns  ff77d9bf05d2 construction uses the P2 M Global Theory T exists adapted frame of isotropic columns  ff77d9bf05d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdaptedFrameOfIsotropicColumnsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdaptedFrameOfIsotropicColumnsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedFrameOfIsotropicColumns
import Definitions.hex_97.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedFrameOfIsotropicColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_adapted_frame_of_isotropic_columns__ff77d9bf05d2 : ∀ (E : Type) [Field E] (r : ℕ) (Y : Submodule E ((Fin r → E) × (Fin r → E))), Module.finrank E Y = r → ∀ (C : Matrix (Fin r) (Fin r) E × Matrix (Fin r) (Fin r) E), Submodule.span E (Set.range fun j => ((fun a => C.1 a j), (fun a => C.2 a j))) = Y → ∀ (s : ℕ) (I : Matrix (Fin r) (Fin s) E), LinearIndependent E I.transpose → (∀ j, ((fun a => I a j), (0 : Fin r → E)) ∈ Y) → ∃ (t : ℕ) (J : Matrix (Fin r) (Fin s) E) (K : Matrix (Fin r) (Fin t) E) (L : Matrix (Fin s) (Fin r) E) (M : Matrix (Fin t) (Fin r) E), C.1 * J = I ∧ C.2 * J = 0 ∧ L * J = 1 ∧ L * K = 0 ∧ M * J = 0 ∧ M * K = 1 ∧ J * L + K * M = 1 := by sorry

alias «GlobalTheory».«T».«exists_adapted_frame_of_isotropic_columns'» := P2M_GlobalTheory_T_exists_adapted_frame_of_isotropic_columns__ff77d9bf05d2
