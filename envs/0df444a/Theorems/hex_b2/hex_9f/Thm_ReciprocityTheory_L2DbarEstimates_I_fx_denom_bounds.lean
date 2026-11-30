-- Prove2me | Theorems.hex_b2.hex_9f.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_denom_bounds
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_denom_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:28.652049+00:00
-- url     : https://prove2.me/theorems/b29f5192-80cf-5139-9e73-4ce89abb95dc
-- title:
--   I: fx denom bounds
-- statement:
--   The I construction uses the fx denom bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FxExpNegWgtLeShell.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FxExpNegWgtLeShell.lean#L35-L57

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_denom_bounds {M : Type*} (n : ℕ) (hB : BasicStatement n M) (g : Fin n → M → ℂ)
    (ph ph2 : M → ℝ) (r : ℝ) (j : ℕ) (ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hbound : ∀ x, (∑ i, ‖g i x‖ ^ 2) * Real.exp (-ph x) ≤ r ^ 2) :
    ∃ Dm > 0, ∀ x, 0 < (xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x ∧
      (xx n g ph r ε x + 1) ^ 2 + eta n g ph r ε x ≤ Dm := by sorry
