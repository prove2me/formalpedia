-- Prove2me | Theorems.hex_a4.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_face_subset_9aa176206bda
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_face_subset_9aa176206bda
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:33:03.820227+00:00
-- url     : https://prove2.me/theorems/a47b034b-ae18-5ef0-b602-72f98e41469d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Vanish face subset 9aa176206bda: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Van
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Vanish face subset 9aa176206bda construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Vanish face subset 9aa176206bda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellResMemLocPart.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellResMemLocPart.lean#L21-L27

import Mathlib
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldChartRingOverPnPtZero
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_dd.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisMore
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc cechBc cechHc
  mIdealOver mConeMapOver chartRingOver quotPart)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_face_subset_9aa176206bda (I : ∀ k, Finset (ι k)) (k : K) (i : ι k) (l : K) :
    Function.update I k ((I k).erase i) l ⊆ I l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechPointVanish».«face_subset» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_face_subset_9aa176206bda
