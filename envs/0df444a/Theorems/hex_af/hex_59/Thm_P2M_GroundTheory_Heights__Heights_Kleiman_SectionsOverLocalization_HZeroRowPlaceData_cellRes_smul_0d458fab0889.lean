-- Prove2me | Theorems.hex_af.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_cellRes_smul_0d458fab0889
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_cellRes_smul_0d458fab0889
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:32:22.784894+00:00
-- url     : https://prove2.me/theorems/af5968cb-23d4-50b1-9020-7f089e1789d4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data cell Res smul 0d458fab0889: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data cell Res smul 0d458fab0889 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data cell Res smul 0d458fab0889 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPartBis.lean#L399-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPartBis.lean#L399-L407

import Mathlib
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Theorems.hex_66.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cellRes_smul_b2795e534fd8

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc mIdealOver mConeMapOver
  chartRingOver quotPart)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
open CechPointVanish
variable [LinearOrder K] [∀ k, LinearOrder (ι k)] {y}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_cellRes_smul_0d458fab0889 {J I : ∀ k, Finset (ι k)} (s : S)
    (x : LocalizedModule (cellMon S J) (MRingOver S ι ⧸ mIdealOver S y)) :
    cellRes S _ J I (s • x) = s • cellRes S _ J I x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«HZeroRowPlaceData».«cellRes_smul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_cellRes_smul_0d458fab0889
