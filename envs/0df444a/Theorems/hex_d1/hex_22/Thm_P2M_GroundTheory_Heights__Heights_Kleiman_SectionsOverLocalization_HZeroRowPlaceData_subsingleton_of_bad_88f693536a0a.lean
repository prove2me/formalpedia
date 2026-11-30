-- Prove2me | Theorems.hex_d1.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_subsingleton_of_bad_88f693536a0a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_subsingleton_of_bad_88f693536a0a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:50.492794+00:00
-- url     : https://prove2.me/theorems/d1223686-3784-5237-8981-b3a5369ec63b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data subsingleton of bad 88f693536a0a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZe
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data subsingleton of bad 88f693536a0a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization HZero Row Place Data subsingleton of bad 88f693536a0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPartBis.lean#L379-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPartBis.lean#L379-L397

import Mathlib
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
import Definitions.hex_5b.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPartBis
import Theorems.hex_90.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_subsingleton_of_bad_fc33443a72c3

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_subsingleton_of_bad_88f693536a0a {I : ∀ k, Finset (ι k)} {k : K} {i : ι k} (hi : i ∈ I k) (hy : y ⟨k, i⟩ = 0) :
    Subsingleton (LocalizedModule (cellMon S I) (MRingOver S ι ⧸ mIdealOver S y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«HZeroRowPlaceData».«subsingleton_of_bad» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_HZeroRowPlaceData_subsingleton_of_bad_88f693536a0a
