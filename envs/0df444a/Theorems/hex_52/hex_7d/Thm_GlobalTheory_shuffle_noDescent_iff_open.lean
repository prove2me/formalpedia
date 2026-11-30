-- Prove2me | Theorems.hex_52.hex_7d.Thm_GlobalTheory_shuffle_noDescent_iff_open
-- name    : GlobalTheory.shuffle_noDescent_iff_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:37:58.613502+00:00
-- url     : https://prove2.me/theorems/527dd345-dc26-50a0-be1b-f567956dced2
-- title:
--   Global Theory: shuffle no Descent iff open
-- statement:
--   The Global Theory construction uses the shuffle no Descent iff open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ShuffleNoDescentIffOpen.lean#L25-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ShuffleNoDescentIffOpen.lean#L25-L72

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_7b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ShuffleNoDescentIffOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory

theorem GlobalTheory.shuffle_noDescent_iff_open :
    ∀ (a b n : ℕ) (σ : Equiv.Perm (Fin n)), n = a + b → (∀ i j : Fin n, i < j → ((j : ℕ) < a ∨ a ≤ (i : ℕ)) → σ i < σ j) → ((∀ i j : Fin n, (i : ℕ) < a → a ≤ (j : ℕ) → (σ j : ℕ) ≠ σ i + 1) ↔ ∀ j : Fin n, (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a) := by sorry
