-- Prove2me | Theorems.hex_77.hex_25.Thm_ReciprocityTheory_L2DbarEstimates_I_ap_cutExt_local
-- name    : ReciprocityTheory.L2DbarEstimates.I.ap_cutExt_local
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:31:31.562155+00:00
-- url     : https://prove2.me/theorems/77254377-f1a5-45d1-98fe-94f1c5a4efbc
-- title:
--   I: ap cut Ext local
-- statement:
--   The I construction uses the ap cut Ext local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/ApplyB.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/ApplyB.lean#L48-L55

import Definitions.hex_b0.hex_5c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_ApplyA
import Definitions.hex_7e.hex_d1.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_ApplyB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff Classical

theorem ReciprocityTheory.L2DbarEstimates.I.ap_cutExt_local {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (ph : M → ℝ) (r : ℝ) (c : M → ℂ) (W : M → Set M) (m : ℝ) (χ : ℝ → ℝ)
    (ε : ℝ) (hS : (zeroSet n g).Finite) (hW : IsLocalData n g ph r W m) (x : M)
    (hx : ev n g ph r x < m) :
    cutExt n z g ph r c W χ ε =ᶠ[𝓝 x] fun y => (χ (ev n g ph r y / ε ^ 2) : ℂ) *
      ((∑ p ∈ hS.toFinset, if x ∈ W p then c p else 0) * jac n z g y) := by sorry
