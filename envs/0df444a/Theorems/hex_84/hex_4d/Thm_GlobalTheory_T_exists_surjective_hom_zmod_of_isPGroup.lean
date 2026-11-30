-- Prove2me | Theorems.hex_84.hex_4d.Thm_GlobalTheory_T_exists_surjective_hom_zmod_of_isPGroup
-- name    : GlobalTheory.T.exists_surjective_hom_zmod_of_isPGroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:21:45.218854+00:00
-- url     : https://prove2.me/theorems/844d9df2-bdad-5409-81eb-00feb8b7b535
-- title:
--   T: exists surjective hom zmod of is PGroup
-- statement:
--   The T construction uses the exists surjective hom zmod of is PGroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSurjHomZmodOfIsPGroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSurjHomZmodOfIsPGroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjHomZmodOfIsPGroup
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjHomZmodOfIsPGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_surjective_hom_zmod_of_isPGroup : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Nontrivial G], IsPGroup p G → ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ := by sorry
