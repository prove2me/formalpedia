-- Prove2me | Theorems.hex_78.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_subset_span_62479923ab8a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_subset_span_62479923ab8a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:54.647324+00:00
-- url     : https://prove2.me/theorems/78b1cca0-b23e-5930-820e-2e42bb2d5682
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span subset span 62479923ab8a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span subset span 62479923ab
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span subset span 62479923ab8a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span subset span 62479923ab8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L49-L60

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_subset_span_62479923ab8a {A B : Subalgebra S Ω} (hAB : A ≤ B) (s : Set Ω) :
    (Submodule.span A s : Set Ω) ⊆ Submodule.span B s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«span_subset_span» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_subset_span_62479923ab8a
