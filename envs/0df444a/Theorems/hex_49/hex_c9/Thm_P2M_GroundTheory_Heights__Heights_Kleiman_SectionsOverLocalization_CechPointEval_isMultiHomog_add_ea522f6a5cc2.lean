-- Prove2me | Theorems.hex_49.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_isMultiHomog_add_ea522f6a5cc2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_isMultiHomog_add_ea522f6a5cc2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:41.153178+00:00
-- url     : https://prove2.me/theorems/49c95327-a3c6-5008-a568-5858da1ae6a3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval is Multi Homog add ea522f6a5cc2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Poin
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval is Multi Homog add ea522f6a5cc2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval is Multi Homog add ea522f6a5cc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L30-L36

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_isMultiHomog_add_ea522f6a5cc2 {p q : MRingOver F ι} {a : K → ℕ} (hp : IsMultiHomog p a)
    (hq : IsMultiHomog q a) : IsMultiHomog (p + q) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechPointEval».«isMultiHomog_add» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_isMultiHomog_add_ea522f6a5cc2
