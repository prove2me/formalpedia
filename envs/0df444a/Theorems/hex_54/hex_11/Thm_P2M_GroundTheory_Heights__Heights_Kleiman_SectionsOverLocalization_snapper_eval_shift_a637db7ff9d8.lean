-- Prove2me | Theorems.hex_54.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_eval_shift_a637db7ff9d8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_eval_shift_a637db7ff9d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:47.71137+00:00
-- url     : https://prove2.me/theorems/5411e12c-021e-5bf1-aaab-276624403e32
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper eval shift a637db7ff9d8: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper eval shift a637db
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper eval shift a637db7ff9d8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper eval shift a637db7ff9d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SnapperComponentMulX.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SnapperComponentMulX.lean#L50-L57

import Mathlib
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
import Definitions.hex_de.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestBis
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_a2.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperComponentMulX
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart CechC)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
omit [Fintype K] [LinearOrder K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_eval_shift_a637db7ff9d8 (p : MvPolynomial K ℚ) (e m : K → ℤ) :
    eval (fun k => ((m - e) k : ℚ)) p =
      eval (fun k => (m k : ℚ)) (bind₁ (fun j => X j - C ((e j : ℤ) : ℚ)) p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«snapper_eval_shift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_eval_shift_a637db7ff9d8
