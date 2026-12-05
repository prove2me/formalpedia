-- Prove2me | Theorems.hex_5f.hex_9e.Thm_Kyprianou_Ch08_StageB_one_sided_exponential_terminal_limit
-- name    : Kyprianou.Ch08.StageB.one_sided_exponential_terminal_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:51:25.624714+00:00
-- url     : https://prove2.me/theorems/5f9ec935-bbc6-58eb-a23a-475357315fd3
-- title:
--   Limit of the capped one-sided stopping payoff
-- statement:
--   The one-sided first-exit payoff is the limit of capped stopped means when the deterministic-time surviving expectation tends to zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Topology

/-- A finite-ruin payoff plus a deterministic-time survival term. No almost-sure
    finiteness assumption on the ruin clock is needed. -/

theorem Kyprianou.Ch08.StageB.one_sided_exponential_terminal_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → WithTop ℝ≥0) (ht : Measurable τ) (V : ℝ≥0 → Ω → ℝ)
    (hV : ∀ s, Integrable (V s) P) (hVn : ∀ s w, 0 ≤ V s w)
    (hVT : Tendsto (fun n : ℕ => ∫ w, V n w ∂P) atTop (𝓝 0))
    (T : Ω → ℝ) (hT : Integrable T P)
    (hTval : ∀ w, τ w ≠ ⊤ → T w = V ((τ w).untopD 0) w)
    (hTtop : ∀ w, τ w = ⊤ → T w = 0) :
    Tendsto (fun n : ℕ => ∫ w, V ((min (τ w) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) w ∂P)
      atTop (𝓝 (∫ w, T w ∂P)) := by sorry
