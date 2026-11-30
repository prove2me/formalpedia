-- Prove2me | Theorems.hex_8f.hex_61.Thm_GlobalTheory_SpanOfResidue_mem_smul_top_of_entries
-- name    : GlobalTheory.SpanOfResidue.mem_smul_top_of_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:16.899801+00:00
-- url     : https://prove2.me/theorems/8f612ac8-aa4f-4d1d-aed3-38815c59bc9b
-- title:
--   Span Of Residue: mem smul top of entries
-- statement:
--   The Span Of Residue construction uses the mem smul top of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmulTopOfEntries.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmulTopOfEntries.lean#L5-L13

import Mathlib
import Definitions.hex_5c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmulTopOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpanOfResidue

theorem GlobalTheory.SpanOfResidue.mem_smul_top_of_entries {A : Type} [CommRing A] {r : ℕ} (I : Ideal A)
    (d : Matrix (Fin r) (Fin r) A) (hd : ∀ i j, d i j ∈ I) :
    d ∈ I • (⊤ : Submodule A (Matrix (Fin r) (Fin r) A)) := by sorry
