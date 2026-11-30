-- Prove2me | Theorems.hex_9a.hex_41.Thm_P2M_GlobalTheory_PsType_minor_one__89982b4d64d3
-- name    : P2M_GlobalTheory_PsType_minor_one__89982b4d64d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:30:34.198511+00:00
-- url     : https://prove2.me/theorems/9a41ad13-db60-4205-afac-ed20e1045be4
-- title:
--   P2 M Global Theory Ps Type minor one  89982b4d64d3: P2 M Global Theory Ps Type minor one  89982b4d64d3
-- statement:
--   The P2 M Global Theory Ps Type minor one  89982b4d64d3 construction uses the P2 M Global Theory Ps Type minor one  89982b4d64d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean#L18-L20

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

theorem P2M_GlobalTheory_PsType_minor_one__89982b4d64d3 {n : ℕ} (m : Fin n) : minor (1 : GL (Fin n) k) m = 1 := by sorry

alias «GlobalTheory».«PsType».«minor_one'» := P2M_GlobalTheory_PsType_minor_one__89982b4d64d3
