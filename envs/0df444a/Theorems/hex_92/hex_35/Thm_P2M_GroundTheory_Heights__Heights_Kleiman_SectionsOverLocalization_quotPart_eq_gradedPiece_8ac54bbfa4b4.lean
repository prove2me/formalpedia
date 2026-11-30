-- Prove2me | Theorems.hex_92.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_quotPart_eq_gradedPiece_8ac54bbfa4b4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_quotPart_eq_gradedPiece_8ac54bbfa4b4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:59.661781+00:00
-- url     : https://prove2.me/theorems/92350881-5f1c-51ca-806b-5e67a170298f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization quot Part eq graded Piece 8ac54bbfa4b4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization quot Part eq grade
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization quot Part eq graded Piece 8ac54bbfa4b4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization quot Part eq graded Piece 8ac54bbfa4b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/QuotPartEqGradedPiece.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/QuotPartEqGradedPiece.lean#L17-L27

import Mathlib
import Definitions.hex_ee.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraSide
import Definitions.hex_5b.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideFurther
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_7d.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotPartEqGradedPiece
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_quotPart_eq_gradedPiece_8ac54bbfa4b4 {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    [∀ k, Fintype (ι k)] (V : Ideal (MvPolynomial (Σ k, ι k) F)) (m : K → ℤ) (hm : ∀ k, 0 ≤ m k) :
    quotPart F V m = NumbersDVR.gradedPiece V (fun k => (m k).toNat) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«quotPart_eq_gradedPiece» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_quotPart_eq_gradedPiece_8ac54bbfa4b4
