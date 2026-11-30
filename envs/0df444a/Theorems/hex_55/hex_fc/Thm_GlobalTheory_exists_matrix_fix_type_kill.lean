-- Prove2me | Theorems.hex_55.hex_fc.Thm_GlobalTheory_exists_matrix_fix_type_kill
-- name    : GlobalTheory.exists_matrix_fix_type_kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:54:37.954933+00:00
-- url     : https://prove2.me/theorems/55fccbf9-497e-4274-af77-a2e8e7cd4faa
-- title:
--   Global Theory: exists matrix fix type kill
-- statement:
--   The Global Theory construction uses the exists matrix fix type kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsDualFormsOfSeparatedTypes.lean#L5-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsDualFormsOfSeparatedTypes.lean#L5-L29

import Mathlib
import Definitions.hex_d1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDualFormsOfSeparatedTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_matrix_fix_type_kill {O A : Type} [CommRing O] {d : ℕ}
    (ρ : A → Matrix (Fin d) (Fin d) O) {T : Type} [DecidableEq T] {r : T → ℕ} (σ : T → A → O)
    (u : (Σ t : T, Fin (r t)) → Fin d → O)
    (hsep : ∀ t t', t ≠ t' → ∃ a, IsUnit (σ t a - σ t' a))
    (heig : ∀ a l, (ρ a).mulVec (u l) = σ l.1 a • u l) (t₀ : T) (S : Finset T) (hS : t₀ ∉ S) :
    ∃ P : Matrix (Fin d) (Fin d) O, (∀ l, l.1 = t₀ → P.mulVec (u l) = u l) ∧
      (∀ l, l.1 ∈ S → P.mulVec (u l) = 0) := by sorry
