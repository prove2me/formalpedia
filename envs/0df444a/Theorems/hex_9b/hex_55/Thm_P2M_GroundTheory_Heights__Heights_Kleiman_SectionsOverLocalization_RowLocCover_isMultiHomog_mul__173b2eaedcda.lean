-- Prove2me | Theorems.hex_9b.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_mul__173b2eaedcda
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_mul__173b2eaedcda
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:35:32.543132+00:00
-- url     : https://prove2.me/theorems/9b55a976-1d0b-547f-a705-443ffaadef76
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover is Multi Homog mul  173b2eaedcda: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Co
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover is Multi Homog mul  173b2eaedcda construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover is Multi Homog mul  173b2eaedcda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L22-L27

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_mul__173b2eaedcda {f g : MRingOver S ι} {a b : K → ℕ} (hf : IsMultiHomog f a)
    (hg : IsMultiHomog g b) : IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowLocCover».«isMultiHomog_mul'» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_isMultiHomog_mul__173b2eaedcda
