-- Prove2me | Theorems.hex_a9.hex_75.Thm_GlobalTheory_ScalarMultipleInSpan_exists_smul_mem_of_mem_span
-- name    : GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:31.367345+00:00
-- url     : https://prove2.me/theorems/a975a4af-7d26-4f29-b6be-b9fd914873bf
-- title:
--   Scalar Multiple In Span: exists smul mem of mem span
-- statement:
--   The Scalar Multiple In Span construction uses the exists smul mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsMoreMore.lean#L5-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsMoreMore.lean#L5-L34

import Mathlib
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ScalarMultipleInSpan

theorem GlobalTheory.ScalarMultipleInSpan.exists_smul_mem_of_mem_span {K : Type} [Field K] [NumberField K] {r : ℕ}
    (E : Submodule (NumberField.RingOfIntegers K) (Fin r → K)) {v : Fin r → K}
    (hv : v ∈ Submodule.span K (↑E : Set (Fin r → K))) :
    ∃ (d : NumberField.RingOfIntegers K), d ≠ (0 : NumberField.RingOfIntegers K) ∧ d • v ∈ E := by sorry
