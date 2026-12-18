-- Prove2me | Theorems.hex_b0.hex_13.Thm_UpperTheory_TNZ_Grp_P_spRes_absPow_unitIncl
-- name    : UpperTheory.TNZ.Grp.P_spRes.absPow_unitIncl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:19:42.160627+00:00
-- url     : https://prove2.me/theorems/b0131a6c-2efa-51b5-b388-fa938b79a85a
-- title:
--   P sp Res: abs Pow unit Incl
-- statement:
--   The P sp Res construction uses the abs Pow unit Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpRes.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpRes.lean#L13-L17

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_08.hex_49.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spRes
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_spRes.absPow_unitIncl (z : ℂ) (u : 𝒪[k]ˣ) : absPow k z (unitIncl k u) = 1 := by sorry
