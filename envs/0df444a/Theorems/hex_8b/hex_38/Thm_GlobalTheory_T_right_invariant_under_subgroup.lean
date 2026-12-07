-- Prove2me | Theorems.hex_8b.hex_38.Thm_GlobalTheory_T_right_invariant_under_subgroup
-- name    : GlobalTheory.T.right_invariant_under_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:36:18.989543+00:00
-- url     : https://prove2.me/theorems/8b388c54-a735-5ace-90ef-e62ecefeff12
-- title:
--   T: right invariant under subgroup
-- statement:
--   The T construction uses the right invariant under subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_01.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.right_invariant_under_subgroup : ∀ (H : Type) [Group H] (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)), RStable G₀ S → CompRed G₀ S → QuotTriv G₀ S → ∀ φ ∈ S, ∀ k ∈ G₀, ∀ g, φ (g * k) = φ g := by sorry
