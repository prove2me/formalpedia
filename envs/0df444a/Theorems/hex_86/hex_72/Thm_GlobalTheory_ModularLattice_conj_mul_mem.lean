-- Prove2me | Theorems.hex_86.hex_72.Thm_GlobalTheory_ModularLattice_conj_mul_mem
-- name    : GlobalTheory.ModularLattice.conj_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:00:18.1938+00:00
-- url     : https://prove2.me/theorems/8672273b-ef83-48b8-8349-75c0bac19321
-- title:
--   Modular Lattice: conj mul mem
-- statement:
--   The Modular Lattice construction uses the conj mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L220-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L220-L225

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ModularLattice.conj_mul_mem {σ : E →+* E} {A b : FractionalIdeal (𝓞 E)⁰ E} (hA : ∀ z ∈ A, σ z ∈ A) (hb : ∀ z ∈ b, σ z ∈ b) :
    ∀ z ∈ A * b, σ z ∈ A * b := by sorry
