-- Prove2me | Theorems.hex_9d.hex_da.Thm_MeasureTheory_IsStoppingTime_biInf_u0027__p2m_98073f2be887
-- name    : MeasureTheory.IsStoppingTime.biInf_u0027__p2m_98073f2be887
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:43:22.056086+00:00
-- url     : https://prove2.me/theorems/9ddae456-c2c0-42ed-b03d-585f147118ab
-- title:
--   Measure Theory Is Stopping Time: bi Inf
-- statement:
--   The source theorem `MeasureTheory.IsStoppingTime.biInf'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/IsStoppingTime.lean#L45-L68

import Mathlib.Probability.Process.Stopping



open MeasureTheory

open Filter Topology in

theorem MeasureTheory.IsStoppingTime.biInf_u0027__p2m_98073f2be887 {ι Ω κ : Type*} {m : MeasurableSpace Ω}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] {f : Filtration ι m} {τ : κ → Ω → WithTop ι} {s : Set κ}
    (hs : s.Countable) [f.IsRightContinuous] (hτ : ∀ n ∈ s, IsStoppingTime f (τ n)) :
    IsStoppingTime f (fun ω ↦ ⨅ n ∈ s, τ n ω) := by sorry
