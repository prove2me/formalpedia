-- Prove2me | Theorems.hex_4e.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_one_mem_locPart_928deb617dd6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_one_mem_locPart_928deb617dd6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:55.243633+00:00
-- url     : https://prove2.me/theorems/4e185ab3-e482-5194-a273-27a008ce6c50
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generated Cech Tie one mem loc Part 928deb617dd6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generate
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generated Cech Tie one mem loc Part 928deb617dd6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generated Cech Tie one mem loc Part 928deb617dd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGeneratedCechTieX.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGeneratedCechTieX.lean#L45-L56

import Mathlib
import Definitions.hex_13.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GeneratedCechTieSt
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fd.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGeneratedCechTieX
import Theorems.hex_ed.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_one_mem_locPart_c9730f40c03f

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cechD locPart cechCc cechZc mIdealOver chartRingOver quotPart
  secOver GeneratedV)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GeneratedCechTie
open HZeroRowPlaceData
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_one_mem_locPart_928deb617dd6 (T : Submonoid (MRingOver S ι)) :
    (1 : LocalizedModule T (MRingOver S ι ⧸ mIdealOver S y)) ∈
      locPart ι (quotPart S (mIdealOver S y)) T 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«GeneratedCechTie».«one_mem_locPart» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_one_mem_locPart_928deb617dd6
