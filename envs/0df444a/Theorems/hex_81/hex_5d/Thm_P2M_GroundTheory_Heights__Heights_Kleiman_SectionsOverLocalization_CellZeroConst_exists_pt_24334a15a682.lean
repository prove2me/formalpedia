-- Prove2me | Theorems.hex_81.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_exists_pt_24334a15a682
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_exists_pt_24334a15a682
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:32:06.758359+00:00
-- url     : https://prove2.me/theorems/815d0cc8-5191-53ab-87db-c7f39ca6ba35
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const exists pt 24334a15a682: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const ex
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const exists pt 24334a15a682 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const exists pt 24334a15a682 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L16-L23

import Mathlib
import Definitions.hex_4b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerMore
import Definitions.hex_5c.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellMeetsPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellZeroConst
variable {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_exists_pt_24334a15a682 (c : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0) : ∃ d : ∀ k, ι k, c = pt d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellZeroConst».«exists_pt» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_exists_pt_24334a15a682
