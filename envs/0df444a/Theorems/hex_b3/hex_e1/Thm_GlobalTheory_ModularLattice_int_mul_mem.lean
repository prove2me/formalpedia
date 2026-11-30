-- Prove2me | Theorems.hex_b3.hex_e1.Thm_GlobalTheory_ModularLattice_int_mul_mem
-- name    : GlobalTheory.ModularLattice.int_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:58:06.876836+00:00
-- url     : https://prove2.me/theorems/b3e1d00b-da9c-4985-a9c6-a9e6d18f70de
-- title:
--   Modular Lattice: int mul mem
-- statement:
--   The Modular Lattice construction uses the int mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L197-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L197-L198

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

theorem GlobalTheory.ModularLattice.int_mul_mem (A : FractionalIdeal (𝓞 E)⁰ E) (o : 𝓞 E) {z : E} (hz : z ∈ A) : algebraMap (𝓞 E) E o * z ∈ A := by sorry
