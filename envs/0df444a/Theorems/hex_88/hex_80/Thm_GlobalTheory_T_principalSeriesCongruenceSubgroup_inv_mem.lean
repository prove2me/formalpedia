-- Prove2me | Theorems.hex_88.hex_80.Thm_GlobalTheory_T_principalSeriesCongruenceSubgroup_inv_mem
-- name    : GlobalTheory.T.principalSeriesCongruenceSubgroup_inv_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:44:39.985218+00:00
-- url     : https://prove2.me/theorems/8880d39a-353e-4543-825b-3cff08e06d59
-- title:
--   T: principal Series Congruence Subgroup inv mem
-- statement:
--   The T construction uses the principal Series Congruence Subgroup inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesCongruenceSubgroupInvMemStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesCongruenceSubgroupInvMemStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMem
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMemStatement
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

theorem GlobalTheory.T.principalSeriesCongruenceSubgroup_inv_mem : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → ∀ a ∈ grp ψ, a⁻¹ ∈ grp ψ := by sorry
