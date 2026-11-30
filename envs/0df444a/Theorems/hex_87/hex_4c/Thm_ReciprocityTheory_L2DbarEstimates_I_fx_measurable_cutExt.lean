-- Prove2me | Theorems.hex_87.hex_4c.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_measurable_cutExt
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_measurable_cutExt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:33.992309+00:00
-- url     : https://prove2.me/theorems/874c3961-3021-5ec0-b641-366d70b5e1bf
-- title:
--   I: fx measurable cut Ext
-- statement:
--   The I construction uses the fx measurable cut Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L411-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L411-L422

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_measurable_cutExt {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (n : ℕ) (z : M → V n) (hz : IsLocalHomeomorph z)
    (g : Fin n → M → ℂ) (hg : ∀ i, Holo n z (g i)) (ph : M → ℝ) (hph : SmoothR n z ph) (r : ℝ)
    (c : M → ℂ) (W : M → Set M) (m : ℝ) (χ : ℝ → ℝ) (hχ : IsCutoff χ) (ε : ℝ)
    (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) :
    Measurable (cutExt n z g ph r c W χ ε) := by sorry
