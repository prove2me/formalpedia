-- Prove2me | Theorems.hex_88.hex_b5.Thm_GlobalTheory_LBC_Model_hasLevelTrace_line
-- name    : GlobalTheory.LBC.Model.hasLevelTrace_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:44:31.423068+00:00
-- url     : https://prove2.me/theorems/88b55bfe-38ef-544d-870c-e5dfd5ca68a8
-- title:
--   Model: has Level Trace line
-- statement:
--   The Model construction uses the has Level Trace line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L17-L33

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC GlobalTheory.LBC.Model
variable {G : Type} [Group G]

theorem GlobalTheory.LBC.Model.hasLevelTrace_line (χ : G →* ℂˣ) {K : Subgroup G} (hK : (K : Set G) ⊆ χ.ker) (A : ℂ →ₗ[ℂ] ℂ) (c : ℂ) :
    HasLevelTrace (ofChar χ) K A c ↔ c = A 1 := by sorry
