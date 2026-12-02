-- Prove2me | Theorems.hex_d7.hex_67.Thm_GlobalTheory_T_principalSeriesCongruenceSubgroup_smoothCharacterDatum
-- name    : GlobalTheory.T.principalSeriesCongruenceSubgroup_smoothCharacterDatum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:45:45.550212+00:00
-- url     : https://prove2.me/theorems/d76780ee-ae4e-5d76-89b2-65145bf2ecc9
-- title:
--   T: principal Series Congruence Subgroup smooth Character Datum
-- statement:
--   The T construction uses the principal Series Congruence Subgroup smooth Character Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesCongruenceSubgroupSmoothCharacterStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesCongruenceSubgroupSmoothCharacterStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupSmoothCharacter
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_45.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupSmoothCharacterStatement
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

theorem GlobalTheory.T.principalSeriesCongruenceSubgroup_smoothCharacterDatum : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → Datum (grp ψ) (theta ψ) ∧ IsOpen (grp ψ) := by sorry
