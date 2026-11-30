-- Prove2me | Theorems.hex_5c.hex_13.Thm_GlobalTheory_MassConj_mem_stabilizer_iff
-- name    : GlobalTheory.MassConj.mem_stabilizer_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:21:35.534284+00:00
-- url     : https://prove2.me/theorems/5c130333-01c5-5d35-8d03-5b0f121a71e1
-- title:
--   Mass Conj: mem stabilizer iff
-- statement:
--   The Mass Conj construction uses the mem stabilizer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStabilizerIff.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStabilizerIff.lean#L36-L46

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]

theorem GlobalTheory.MassConj.mem_stabilizer_iff (δ : H) (p : ConjPair H X) :
    δ ∈ MulAction.stabilizer H p ↔ δ * p.elt = p.elt * δ ∧ δ • p.pt = p.pt := by sorry
