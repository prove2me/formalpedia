-- Prove2me | Theorems.hex_ce.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exp_neg_wgt_le_shell
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_exp_neg_wgt_le_shell
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:25.599534+00:00
-- url     : https://prove2.me/theorems/ce3b1d0a-6f11-5fc5-bc97-55d3dcb74c6c
-- title:
--   I: fx exp neg wgt le shell
-- statement:
--   The I construction uses the fx exp neg wgt le shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FxExpNegWgtLeShell.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FxExpNegWgtLeShell.lean#L25-L33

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_exp_neg_wgt_le_shell {M : Type*} (n : ℕ) (g : Fin n → M → ℂ) (ph ph2 : M → ℝ) (r : ℝ)
    (j : ℕ) (ε δ : ℝ) (hε : 0 < ε) (x : M) (hx : ε ^ 2 / 2 ≤ ev n g ph r x) :
    Real.exp (-wgt n g ph ph2 r j δ x) ≤
      Real.exp (-ph2 x - ((n : ℝ) + j) * ph x) * ev n g ph r x ^ (-(n : ℝ)) := by sorry
