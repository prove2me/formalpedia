-- Prove2me | Theorems.hex_6d.hex_e8.Thm_PositivityTheory_Rg_Sw_AbsSt_TSC_iteratedDeriv_sum_on
-- name    : PositivityTheory.Rg.Sw.AbsSt.TSC.iteratedDeriv_sum_on
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:00:01.814501+00:00
-- url     : https://prove2.me/theorems/6de816ad-c1ca-4eb9-b0a0-af9368fbd5a7
-- title:
--   TSC: iterated Deriv sum on
-- statement:
--   The TSC construction uses the iterated Deriv sum on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/IteratedDerivSumOn.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/IteratedDerivSumOn.lean#L9-L29

import Mathlib
import Definitions.hex_ab.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IteratedDerivSumOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.TSC

theorem PositivityTheory.Rg.Sw.AbsSt.TSC.iteratedDeriv_sum_on {ι : Type} (s : Finset ι) {U : Set ℂ} (hU : IsOpen U) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) (r : ℕ) :
    (∀ i ∈ s, DifferentiableOn ℂ (iteratedDeriv r (f i)) U) ∧
    EqOn (iteratedDeriv r (fun w => ∑ i ∈ s, f i w)) (fun w => ∑ i ∈ s, iteratedDeriv r (f i) w) U := by sorry
