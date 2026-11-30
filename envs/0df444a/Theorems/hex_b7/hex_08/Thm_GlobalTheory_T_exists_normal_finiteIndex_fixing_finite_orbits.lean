-- Prove2me | Theorems.hex_b7.hex_08.Thm_GlobalTheory_T_exists_normal_finiteIndex_fixing_finite_orbits
-- name    : GlobalTheory.T.exists_normal_finiteIndex_fixing_finite_orbits
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:42.87149+00:00
-- url     : https://prove2.me/theorems/b70866d5-3e5a-5c87-ac83-2a3f2f12bc37
-- title:
--   T: exists normal finite Index fixing finite orbits
-- statement:
--   The T construction uses the exists normal finite Index fixing finite orbits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalFiniteIndexFixingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalFiniteIndexFixingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_49.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalFiniteIndexFixing
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalFiniteIndexFixingStatement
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

theorem GlobalTheory.T.exists_normal_finiteIndex_fixing_finite_orbits : ∀ (L : Type) [Field L] (G : Type) [Group G] [MulSemiringAction G L] (S : Finset L), (∀ s ∈ S, (MulAction.orbit G s).Finite) → ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ (∀ s ∈ S, s ∈ Fix L U) ∧ ∀ h : G, h ∉ U → ∃ x ∈ Fix L U, h • x ≠ x := by sorry
