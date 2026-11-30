-- Prove2me | Theorems.hex_d5.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_evMap_mul_57c58301c048
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_evMap_mul_57c58301c048
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:24.283141+00:00
-- url     : https://prove2.me/theorems/d50e833a-e846-51ba-9ccf-636b636c1d75
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generated Cech Tie ev Map mul 57c58301c048: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generated Cech
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generated Cech Tie ev Map mul 57c58301c048 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Generated Cech Tie ev Map mul 57c58301c048 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGeneratedCechTieX.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PGeneratedCechTieX.lean#L24-L34

import Mathlib
import Definitions.hex_13.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GeneratedCechTieSt
import Definitions.hex_52.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegreeOneCellEqChartUpdate
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fd.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGeneratedCechTieX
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_evMap_mul_57c58301c048 {I : ∀ k, Finset (ι k)} (hI : Good y I)
    (x x' : LocalizedModule (cellMon S I) (MRingOver S ι ⧸ mIdealOver S y)) :
    evMap y I (x * x') = evMap y I x * evMap y I x' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«GeneratedCechTie».«evMap_mul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GeneratedCechTie_evMap_mul_57c58301c048
