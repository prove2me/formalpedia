-- Prove2me | Theorems.hex_9b.hex_b8.Thm_GlobalTheory_PsType_theta_one_and_near
-- name    : GlobalTheory.PsType.theta_one_and_near
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:50.547237+00:00
-- url     : https://prove2.me/theorems/9bb83b6e-3624-546f-819f-93eafc367209
-- title:
--   Ps Type: theta one and near
-- statement:
--   The Ps Type construction uses the theta one and near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L40-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L40-L68

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
import Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOne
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PsType.theta_one_and_near : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), (∀ i, IsSmoothChar (ψ i)) →
    theta ψ 1 = 1 ∧ ∃ U ∈ nhds (1 : GL (Fin n) k), ∀ g ∈ U, theta ψ g = 1 := by sorry
