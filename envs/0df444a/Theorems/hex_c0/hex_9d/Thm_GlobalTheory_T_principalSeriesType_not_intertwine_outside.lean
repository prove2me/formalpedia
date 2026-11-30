-- Prove2me | Theorems.hex_c0.hex_9d.Thm_GlobalTheory_T_principalSeriesType_not_intertwine_outside
-- name    : GlobalTheory.T.principalSeriesType_not_intertwine_outside
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:28.046575+00:00
-- url     : https://prove2.me/theorems/c09d5f47-7931-4877-86fe-0edfc634b721
-- title:
--   T: principal Series Type not intertwine outside
-- statement:
--   The T construction uses the principal Series Type not intertwine outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeNotIntertwineOutsideStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeNotIntertwineOutsideStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeNotIntertwineOutside
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeNotIntertwineOutsideStatement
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

theorem GlobalTheory.T.principalSeriesType_not_intertwine_outside : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → ∀ y ∈ KO k (Fin n), y ∉ grp ψ → ∃ j ∈ grp ψ, y * j * y⁻¹ ∈ grp ψ ∧ theta ψ j ≠ theta ψ (y * j * y⁻¹) := by sorry
