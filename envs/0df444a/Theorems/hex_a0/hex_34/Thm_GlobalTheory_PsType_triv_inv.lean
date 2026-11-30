-- Prove2me | Theorems.hex_a0.hex_34.Thm_GlobalTheory_PsType_triv_inv
-- name    : GlobalTheory.PsType.triv_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:53.324312+00:00
-- url     : https://prove2.me/theorems/a0342d21-94b3-5d51-aaff-061d8161a2e4
-- title:
--   Ps Type: triv inv
-- statement:
--   The Ps Type construction uses the triv inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTrivialOnUnitsModConductorUnitCharacterValuePr.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsTrivialOnUnitsModConductorUnitCharacterValuePr.lean#L35-L37

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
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

theorem GlobalTheory.PsType.triv_inv (χ : kˣ →* ℂˣ) (x : k) (h : Triv χ x) : Triv χ⁻¹ x := by sorry
