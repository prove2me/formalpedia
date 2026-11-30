-- Prove2me | Theorems.hex_7f.hex_46.Thm_GlobalTheory_T_principalSeriesTypeCharacter_eq_one_near_one
-- name    : GlobalTheory.T.principalSeriesTypeCharacter_eq_one_near_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:34:45.703629+00:00
-- url     : https://prove2.me/theorems/7f46fc01-36bd-589a-a934-a5dfdf89b897
-- title:
--   T: principal Series Type Character eq one near one
-- statement:
--   The T construction uses the principal Series Type Character eq one near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOne
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_54.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principalSeriesTypeCharacter_eq_one_near_one : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), (∀ i, IsSmoothChar (ψ i)) → theta ψ 1 = 1 ∧ ∃ U ∈ nhds (1 : GL (Fin n) k), ∀ g ∈ U, theta ψ g = 1 := by sorry
