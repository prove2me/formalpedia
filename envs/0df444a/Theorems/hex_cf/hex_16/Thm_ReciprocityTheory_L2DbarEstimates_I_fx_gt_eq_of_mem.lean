-- Prove2me | Theorems.hex_cf.hex_16.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_gt_eq_of_mem
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_gt_eq_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:30.527719+00:00
-- url     : https://prove2.me/theorems/cf16c6dc-2776-513a-be7a-7c2ea7999e73
-- title:
--   I: fx gt eq of mem
-- statement:
--   The I construction uses the fx gt eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L365-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L365-L378

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.I.fx_gt_eq_of_mem {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (ph : M → ℝ) (r : ℝ) (c : M → ℂ) (W : M → Set M) (m : ℝ)
    (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) (p : M) (hp : p ∈ zeroSet n g)
    (x : M) (hx : x ∈ W p) : gt n z g c W x = c p * jac n z g x := by sorry
