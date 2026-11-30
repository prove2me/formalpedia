-- Prove2me | Theorems.hex_66.hex_77.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exp_neg_wgt
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_exp_neg_wgt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:46.382621+00:00
-- url     : https://prove2.me/theorems/6677e86a-0a2f-5dd4-a6c3-92fd17684ac0
-- title:
--   I: fx exp neg wgt
-- statement:
--   The I construction uses the fx exp neg wgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FxExpNegWgtLeShell.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FxExpNegWgtLeShell.lean#L17-L23

import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
import Definitions.hex_fa.hex_0c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedC
import Definitions.hex_0d.hex_30.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FxExpNegWgtLeShell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.I.fx_exp_neg_wgt {M : Type*} (n : ℕ) (g : Fin n → M → ℂ) (ph ph2 : M → ℝ) (r : ℝ) (j : ℕ)
    (δ : ℝ) (x : M) (h : 0 < ev n g ph r x + δ ^ 2) :
    Real.exp (-wgt n g ph ph2 r j δ x) =
      Real.exp (-ph2 x - ((n : ℝ) + j) * ph x) * (ev n g ph r x + δ ^ 2) ^ (-(n : ℝ)) := by sorry
