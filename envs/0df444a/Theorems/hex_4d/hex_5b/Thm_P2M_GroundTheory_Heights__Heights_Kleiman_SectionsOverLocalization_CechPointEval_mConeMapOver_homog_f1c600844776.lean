-- Prove2me | Theorems.hex_4d.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_mConeMapOver_homog_f1c600844776
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_mConeMapOver_homog_f1c600844776
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:30:58.984584+00:00
-- url     : https://prove2.me/theorems/4d5bd2d3-db74-57fa-8fda-4a7af71d858e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval m Cone Map Over homog f1c600844776: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech P
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval m Cone Map Over homog f1c600844776 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval m Cone Map Over homog f1c600844776 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L89-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L89-L104

import Mathlib
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
import Definitions.hex_56.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsHomogOfMemQuotPart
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cellMon cellRes locPart mIdealOver mConeMapOver chartRingOver quotPart)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointEval
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_mConeMapOver_homog_f1c600844776 {g : MRingOver F ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    mConeMapOver F y g = C (aeval y g) * ∏ k, (X k : MvPolynomial K Ω) ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechPointEval».«mConeMapOver_homog» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_mConeMapOver_homog_f1c600844776
