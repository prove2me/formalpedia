-- Prove2me | Theorems.hex_55.hex_07.Thm_CompanionTheory_rg_gu_whit_whitRankIrr
-- name    : CompanionTheory.rg.gu.whit.whitRankIrr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:23.579153+00:00
-- url     : https://prove2.me/theorems/5507f399-093a-533b-97cf-517604855ba5
-- title:
--   whit: whit Rank Irr
-- statement:
--   The whit construction uses the whit Rank Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/WhitCuspOfSegCuspGeneric.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/WhitCuspOfSegCuspGeneric.lean#L18-L19

import Mathlib
import Definitions.hex_6e.hex_c7.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitLeOneOfDict
import Definitions.hex_50.hex_09.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_UnipBEqUnipotent
import Definitions.hex_71.hex_e3.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_RankDual
import Definitions.hex_e7.hex_1f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_WhitCuspOfSegCuspGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open CompanionTheory CompanionTheory.rg CompanionTheory.rg.gu CompanionTheory.rg.gu.whit
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.rg.gu.whit.whitRankIrr : GlobalTheory.BZSeg.WhitRankIrr k := by sorry
