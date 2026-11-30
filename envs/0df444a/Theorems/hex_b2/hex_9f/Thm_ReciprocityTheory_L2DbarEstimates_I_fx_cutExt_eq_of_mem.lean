-- Prove2me | Theorems.hex_b2.hex_9f.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_cutExt_eq_of_mem
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_cutExt_eq_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:25.227836+00:00
-- url     : https://prove2.me/theorems/b29f84e2-ba60-5eb8-883c-b2117a25c658
-- title:
--   I: fx cut Ext eq of mem
-- statement:
--   The I construction uses the fx cut Ext eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L436-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L436-L446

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_cutExt_eq_of_mem {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (ph : M → ℝ) (r : ℝ) (c : M → ℂ) (W : M → Set M) (m : ℝ) (χ : ℝ → ℝ)
    (hχ : IsCutoff χ) (ε : ℝ) (hε : 0 < ε)
    (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) (p : M) (hp : p ∈ zeroSet n g)
    (x : M) (hx : x ∈ W p) (hev : ev n g ph r x ≤ ε ^ 2 / 2) :
    cutExt n z g ph r c W χ ε x = c p * jac n z g x := by sorry
