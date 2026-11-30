-- Prove2me | Theorems.hex_9b.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Regular_mollifiedLowerBound_hyp_9e4921481e91
-- name    : P2M_GroundTheory_Heights__Heights_Regular_mollifiedLowerBound_hyp_9e4921481e91
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T13:34:15.690236+00:00
-- url     : https://prove2.me/theorems/9bb06e5a-1f4f-5e0f-bae4-9a6510699df7
-- title:
--   P2 M Ground Theory Heights  Heights Regular mollified Lower Bound hyp 9e4921481e91: P2 M Ground Theory Heights  Heights Regular mollified Lower Bound hyp 9e4921481e91
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular mollified Lower Bound hyp 9e4921481e91 construction uses the P2 M Ground Theory Heights  Heights Regular mollified Lower Bound hyp 9e4921481e91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/Statements.lean#L325-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/Statements.lean#L325-L332

import Mathlib
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Matrix
open scoped ContDiff
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt regMax)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Regular_mollifiedLowerBound_hyp_9e4921481e91 (D : ℕ) : ∃ (ρ : Mollifier D) (b : ℝ),
    IsOpen (ball (0 : Fin D → ℂ) 2) ∧ IsPsh (ball (0 : Fin D → ℂ) 2) (fun z => ∑ j, ‖z j‖ ^ 2) ∧
      (0 : ℝ) < 1 / 2 ∧ closedBall (0 : Fin D → ℂ) (2 * (1 / 2)) ⊆ ball 0 2 ∧
      ∀ w, ρ.toFun w ≤ b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«mollifiedLowerBound_hyp» := P2M_GroundTheory_Heights__Heights_Regular_mollifiedLowerBound_hyp_9e4921481e91
