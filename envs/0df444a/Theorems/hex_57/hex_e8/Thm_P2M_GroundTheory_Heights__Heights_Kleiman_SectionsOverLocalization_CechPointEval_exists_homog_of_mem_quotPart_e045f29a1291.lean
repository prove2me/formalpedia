-- Prove2me | Theorems.hex_57.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_homog_of_mem_quotPart_e045f29a1291
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_homog_of_mem_quotPart_e045f29a1291
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:00.639326+00:00
-- url     : https://prove2.me/theorems/57e86679-d85a-5c13-a6b9-f4fc65a0397f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval exists homog of mem quot Part e045f29a1291: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localizatio
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval exists homog of mem quot Part e045f29a1291 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Point Eval exists homog of mem quot Part e045f29a1291 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L209-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsHomogOfMemQuotPart.lean#L209-L232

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
variable {V : Ideal (MRingOver F ι)}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_homog_of_mem_quotPart_e045f29a1291 {d : K → ℤ} {m : MRingOver F ι ⧸ V} (hm : m ∈ quotPart F V d) :
    ∃ g : MRingOver F ι, IsMultiHomog g (fun k => (d k).toNat) ∧ ((∀ k, 0 ≤ d k) ∨ g = 0) ∧
      Ideal.Quotient.mk V g = m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechPointEval».«exists_homog_of_mem_quotPart» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointEval_exists_homog_of_mem_quotPart_e045f29a1291
