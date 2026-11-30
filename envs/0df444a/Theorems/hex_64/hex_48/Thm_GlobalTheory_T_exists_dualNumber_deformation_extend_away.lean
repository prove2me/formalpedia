-- Prove2me | Theorems.hex_64.hex_48.Thm_GlobalTheory_T_exists_dualNumber_deformation_extend_away
-- name    : GlobalTheory.T.exists_dualNumber_deformation_extend_away
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:46.771561+00:00
-- url     : https://prove2.me/theorems/6448e333-3cf8-4781-8805-93918e13b204
-- title:
--   T: exists dual Number deformation extend away
-- statement:
--   The T construction uses the exists dual Number deformation extend away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberDeformationExtendsAwayStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberDeformationExtendsAwayStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ea.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAway
import Mathlib
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_dualNumber_deformation_extend_away : ∀ {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S'] (g : S) [IsLocalization.Away g S'] (d : S →+* DualNumber S), (∀ s, (d s).fst = s) → ∃ d' : S' →+* DualNumber S', (∀ s, (d' s).fst = s) ∧ ∀ s, (d' (algebraMap S S' s)).snd = algebraMap S S' (d s).snd := by sorry
