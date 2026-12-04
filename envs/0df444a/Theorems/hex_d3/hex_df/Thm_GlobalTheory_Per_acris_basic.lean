-- Prove2me | Theorems.hex_d3.hex_df.Thm_GlobalTheory_Per_acris_basic
-- name    : GlobalTheory.Per.acris_basic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:52.170485+00:00
-- url     : https://prove2.me/theorems/d3df8060-a3ac-58b3-883f-6168d0b2a37a
-- title:
--   Per: acris basic
-- statement:
--   The Per construction uses the acris basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletionBasicOfEquiv.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletionBasicOfEquiv.lean#L10-L17

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_49.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionBasicOfEquiv
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Per

theorem GlobalTheory.Per.acris_basic : ∀ (l : ℕ) [Fact l.Prime], (∀ x : Formalism.Per.Acris l, ((l : ℕ) : Formalism.Per.Acris l) * x = 0 → x = 0) ∧ IsAdicComplete (Ideal.span {((l : ℕ) : Formalism.Per.Acris l)}) (Formalism.Per.Acris l) ∧ (∀ (k : ℕ) (x : Formalism.Per.Acris l), ∃ d : ↥(Formalism.Per.Acris0 l), x - algebraMap ↥(Formalism.Per.Acris0 l) (Formalism.Per.Acris l) d ∈ Ideal.span {((l : ℕ) : Formalism.Per.Acris l) ^ k}) ∧ ∀ (k : ℕ) (d : ↥(Formalism.Per.Acris0 l)), algebraMap ↥(Formalism.Per.Acris0 l) (Formalism.Per.Acris l) d ∈ Ideal.span {((l : ℕ) : Formalism.Per.Acris l) ^ k} ↔ d ∈ Ideal.span {((l : ℕ) : ↥(Formalism.Per.Acris0 l)) ^ k} := by sorry
