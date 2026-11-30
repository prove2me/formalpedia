-- Prove2me | Theorems.hex_8c.hex_01.Thm_GlobalTheory_ModularLattice_conj_inv_mem
-- name    : GlobalTheory.ModularLattice.conj_inv_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:00:03.672142+00:00
-- url     : https://prove2.me/theorems/8c017992-1115-4315-aed9-9eb78ffe90f6
-- title:
--   Modular Lattice: conj inv mem
-- statement:
--   The Modular Lattice construction uses the conj inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L227-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L227-L234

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

theorem GlobalTheory.ModularLattice.conj_inv_mem {σ : E →+* E} (hσ : ∀ x, σ (σ x) = x) {A : FractionalIdeal (𝓞 E)⁰ E} (hA0 : A ≠ 0)
    (hA : ∀ z ∈ A, σ z ∈ A) : ∀ z ∈ A⁻¹, σ z ∈ A⁻¹ := by sorry
