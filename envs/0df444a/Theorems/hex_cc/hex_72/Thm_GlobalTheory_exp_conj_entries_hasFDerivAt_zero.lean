-- Prove2me | Theorems.hex_cc.hex_72.Thm_GlobalTheory_exp_conj_entries_hasFDerivAt_zero
-- name    : GlobalTheory.exp_conj_entries_hasFDerivAt_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:47:40.802994+00:00
-- url     : https://prove2.me/theorems/cc722eb5-8c74-588a-9fd1-ec8845766688
-- title:
--   Global Theory: exp conj entries has FDeriv At zero
-- statement:
--   The Global Theory construction uses the exp conj entries has FDeriv At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpConjEntriesHasFDerivAtZero.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpConjEntriesHasFDerivAtZero.lean#L5-L37

import Mathlib
import Definitions.hex_44.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpConjEntriesHasFDerivAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exp_conj_entries_hasFDerivAt_zero : ∀ (n : ℕ) (ι : Type) [Fintype ι] (A : (ι → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) (p : ι → Fin n × Fin n), (∃ L : (ι → ℂ) →L[ℝ] (ι → ℂ), (∀ w x, L w x = A w (p x).1 (p x).2) ∧ HasFDerivAt (fun (w : ι → ℂ) (x : ι) => (NormedSpace.exp (A w) : Matrix (Fin n) (Fin n) ℂ) (p x).1 (p x).2) L 0) ∧ ∀ s : Matrix (Fin n) (Fin n) ℂ, ∃ L : (ι → ℂ) →L[ℝ] (ι → ℂ), (∀ w x, L w x = (s * A w - A w * s) (p x).1 (p x).2) ∧ HasFDerivAt (fun (w : ι → ℂ) (x : ι) => (NormedSpace.exp (-A w) * s * NormedSpace.exp (A w) : Matrix (Fin n) (Fin n) ℂ) (p x).1 (p x).2) L 0 := by sorry
