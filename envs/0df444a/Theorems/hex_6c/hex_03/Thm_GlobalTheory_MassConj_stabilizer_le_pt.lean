-- Prove2me | Theorems.hex_6c.hex_03.Thm_GlobalTheory_MassConj_stabilizer_le_pt
-- name    : GlobalTheory.MassConj.stabilizer_le_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:06:48.926516+00:00
-- url     : https://prove2.me/theorems/6c03e718-f6f1-5fd2-9e31-7523819950e5
-- title:
--   Mass Conj: stabilizer le pt
-- statement:
--   The Mass Conj construction uses the stabilizer le pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStabilizerIff.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStabilizerIff.lean#L30-L34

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

theorem GlobalTheory.MassConj.stabilizer_le_pt (p : ConjPair H X) :
    MulAction.stabilizer H p ≤ MulAction.stabilizer H p.pt := by sorry
