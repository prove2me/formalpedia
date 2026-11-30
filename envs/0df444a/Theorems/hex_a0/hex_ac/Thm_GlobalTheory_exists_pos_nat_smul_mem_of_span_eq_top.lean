-- Prove2me | Theorems.hex_a0.hex_ac.Thm_GlobalTheory_exists_pos_nat_smul_mem_of_span_eq_top
-- name    : GlobalTheory.exists_pos_nat_smul_mem_of_span_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:52.775876+00:00
-- url     : https://prove2.me/theorems/a0acc626-c9ca-4c57-84f0-02713a8577b6
-- title:
--   Global Theory: exists pos nat smul mem of span eq top
-- statement:
--   The Global Theory construction uses the exists pos nat smul mem of span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfSpanningNumberFieldLattice.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfSpanningNumberFieldLattice.lean#L8-L18

import Mathlib
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIsIntegral
import Definitions.hex_a3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfSpanningNumberFieldLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.exists_pos_nat_smul_mem_of_span_eq_top (E : Type) [Field E] [NumberField E] (r : ℕ)
    (Λ : Submodule (NumberField.RingOfIntegers E) (Fin r → E))
    (h : Submodule.span E (Λ : Set (Fin r → E)) = ⊤) (v : Fin r → E) :
    ∃ q : ℕ, 0 < q ∧ (q : E) • v ∈ Λ := by sorry
