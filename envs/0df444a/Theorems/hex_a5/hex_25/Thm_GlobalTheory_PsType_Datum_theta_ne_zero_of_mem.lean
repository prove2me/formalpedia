-- Prove2me | Theorems.hex_a5.hex_25.Thm_GlobalTheory_PsType_Datum_theta_ne_zero_of_mem
-- name    : GlobalTheory.PsType.Datum.theta_ne_zero_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:25:54.099607+00:00
-- url     : https://prove2.me/theorems/a5255025-71b1-4f51-8c35-96e8a8d64856
-- title:
--   Datum: theta ne zero of mem
-- statement:
--   The Datum construction uses the theta ne zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterEigenspaceIsComplPrincipalSeriesTwisted.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterEigenspaceIsComplPrincipalSeriesTwisted.lean#L9-L14

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_2c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterAverageEigenvectorCompactSubgroupStatement
import Definitions.hex_30.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAverageTwistedSpanEqZeroStatement
import Definitions.hex_90.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterEigenspaceIsComplPrincipalSeriesTwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType

theorem GlobalTheory.PsType.Datum.theta_ne_zero_of_mem {G : Type} [Group G] [TopologicalSpace G] {H : Set G} {θ : G → ℂ}
    (hD : Datum H θ) {j : G} (hj : j ∈ H) : θ j ≠ 0 := by sorry
