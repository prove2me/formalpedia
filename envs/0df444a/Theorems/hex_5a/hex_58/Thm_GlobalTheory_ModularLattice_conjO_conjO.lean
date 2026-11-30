-- Prove2me | Theorems.hex_5a.hex_58.Thm_GlobalTheory_ModularLattice_conjO_conjO
-- name    : GlobalTheory.ModularLattice.conjO_conjO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:59:48.776719+00:00
-- url     : https://prove2.me/theorems/5a585558-7702-5e76-ae37-8757c96bb01a
-- title:
--   Modular Lattice: conj O conj O
-- statement:
--   The Modular Lattice construction uses the conj O conj O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L194-L195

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

theorem GlobalTheory.ModularLattice.conjO_conjO {σ : E →+* E} (hσ : ∀ x, σ (σ x) = x) (o : 𝓞 E) : conjO σ (conjO σ o) = o := by sorry
