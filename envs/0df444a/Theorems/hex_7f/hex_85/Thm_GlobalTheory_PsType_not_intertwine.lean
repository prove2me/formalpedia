-- Prove2me | Theorems.hex_7f.hex_85.Thm_GlobalTheory_PsType_not_intertwine
-- name    : GlobalTheory.PsType.not_intertwine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:02:18.028694+00:00
-- url     : https://prove2.me/theorems/7f858feb-b872-44ed-bd57-b66bf117695a
-- title:
--   Ps Type: not intertwine
-- statement:
--   The Ps Type construction uses the not intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeNotIntertwineOutside.lean#L13-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeNotIntertwineOutside.lean#L13-L76

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Definitions.hex_f1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterRankOnePerturbationStatement
import Definitions.hex_80.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRankOneCornerPrincipalSeriesCongruenceStatement
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeNotIntertwineOutside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.not_intertwine : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → ∀ y ∈ KO k (Fin n), y ∉ grp ψ → ∃ j ∈ grp ψ, y * j * y⁻¹ ∈ grp ψ ∧ theta ψ j ≠ theta ψ (y * j * y⁻¹) := by sorry
