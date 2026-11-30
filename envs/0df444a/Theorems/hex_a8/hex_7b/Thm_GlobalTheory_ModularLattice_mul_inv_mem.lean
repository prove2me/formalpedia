-- Prove2me | Theorems.hex_a8.hex_7b.Thm_GlobalTheory_ModularLattice_mul_inv_mem
-- name    : GlobalTheory.ModularLattice.mul_inv_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:58:23.656261+00:00
-- url     : https://prove2.me/theorems/a87b0482-ccaf-5bf9-a4db-70892ad4a362
-- title:
--   Modular Lattice: mul inv mem
-- statement:
--   The Modular Lattice construction uses the mul inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L206-L209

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

theorem GlobalTheory.ModularLattice.mul_inv_mem {A b : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) {z u : E} (hz : z ∈ A * b) (hu : u ∈ b⁻¹) :
    u * z ∈ A := by sorry
