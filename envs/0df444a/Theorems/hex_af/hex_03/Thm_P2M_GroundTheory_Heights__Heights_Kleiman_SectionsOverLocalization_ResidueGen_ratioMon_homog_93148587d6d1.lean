-- Prove2me | Theorems.hex_af.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_ratioMon_homog_93148587d6d1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_ratioMon_homog_93148587d6d1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:36:14.379454+00:00
-- url     : https://prove2.me/theorems/af03c225-5edb-4d8d-8f4f-6ac5977b01a4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen ratio Mon homog 93148587d6d1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen rati
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen ratio Mon homog 93148587d6d1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Residue Gen ratio Mon homog 93148587d6d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RatioMonHomog.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RatioMonHomog.lean#L22-L28

import Mathlib
import Definitions.hex_22.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestSide
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_05.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RatioMonHomog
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver secOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_ratioMon_homog_93148587d6d1 (β : K → ℤ) :
    ∃ a : K → ℕ, ∀ c d : ∀ k, ι k, IsMultiHomog (ResidueGen.ratioMon (F := F) β c d) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ResidueGen».«ratioMon_homog» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueGen_ratioMon_homog_93148587d6d1
