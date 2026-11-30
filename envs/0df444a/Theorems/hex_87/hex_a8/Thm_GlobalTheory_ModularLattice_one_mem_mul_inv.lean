-- Prove2me | Theorems.hex_87.hex_a8.Thm_GlobalTheory_ModularLattice_one_mem_mul_inv
-- name    : GlobalTheory.ModularLattice.one_mem_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:58:23.16642+00:00
-- url     : https://prove2.me/theorems/87a8fd40-584d-4b17-aec5-af3716bf8e92
-- title:
--   Modular Lattice: one mem mul inv
-- statement:
--   The Modular Lattice construction uses the one mem mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L203-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L203-L204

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

theorem GlobalTheory.ModularLattice.one_mem_mul_inv {b : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) : (1 : E) ∈ b * b⁻¹ := by sorry
