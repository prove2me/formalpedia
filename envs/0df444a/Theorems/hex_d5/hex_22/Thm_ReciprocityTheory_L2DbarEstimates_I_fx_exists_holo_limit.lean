-- Prove2me | Theorems.hex_d5.hex_22.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_exists_holo_limit
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_exists_holo_limit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:25.519892+00:00
-- url     : https://prove2.me/theorems/d522adf6-9294-53d1-a409-3ea1871fc3dc
-- title:
--   I: fx exists holo limit
-- statement:
--   The I construction uses the fx exists holo limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedC.lean#L18-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedC.lean#L18-L166

import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Definitions.hex_fa.hex_0c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedC
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_exists_holo_limit {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (n : ℕ) (X : EtaleStein n M) (ps : M → ℝ) (hps : SmoothR n X.z ps)
    (hC : HoloClosedNeed n M) (hE : EvalNeed n M) (hCVX : CVXNeed.{u})
    (S : Set M) (hS : S.Finite) (a : M → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (F : ℕ → M → ℂ) (hF : ∀ k, Holo n X.z (F k))
    (hB : ∀ k, wint n X.z (F k) ps ≤ ENNReal.ofReal B)
    (hlim : ∀ p ∈ S, Tendsto (fun k => F k p) atTop (𝓝 (a p))) :
    ∃ G : M → ℂ, Holo n X.z G ∧ (∀ p ∈ S, G p = a p) ∧ wint n X.z G ps ≤ ENNReal.ofReal B := by sorry
