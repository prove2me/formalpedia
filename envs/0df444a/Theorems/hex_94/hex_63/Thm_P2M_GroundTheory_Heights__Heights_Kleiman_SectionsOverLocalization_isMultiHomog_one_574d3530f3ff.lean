-- Prove2me | Theorems.hex_94.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomog_one_574d3530f3ff
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomog_one_574d3530f3ff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:51.264613+00:00
-- url     : https://prove2.me/theorems/9463bf75-e59b-5ddf-b8d5-4a7a085e1a53
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Homog one 574d3530f3ff: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Homog one 574d35
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Homog one 574d3530f3ff construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Homog one 574d3530f3ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/QuotPartEqGradedPiece.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/QuotPartEqGradedPiece.lean#L29-L37

import Mathlib
import Definitions.hex_ee.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraSide
import Definitions.hex_5b.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideFurther
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_7d.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotPartEqGradedPiece
import Theorems.hex_63.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_one_f1be184c786e
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664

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
open MvPolynomial Filter ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc cechZc cechBc cechCc locPart quotPart Cell cellMon)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomog_one_574d3530f3ff {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] :
    IsMultiHomog (1 : MRingOver S ι) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isMultiHomog_one» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiHomog_one_574d3530f3ff
