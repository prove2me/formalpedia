-- Prove2me | Theorems.hex_6b.hex_2e.Thm_Noba2021_Bridges_shrinkingJumpCutoffIntegral
-- name    : Noba2021.Bridges.shrinkingJumpCutoffIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:56.9414+00:00
-- url     : https://prove2.me/theorems/6b2e1165-8c6e-5f09-b3f9-dbc7247ac12a
-- title:
--   Convergence of integrals as the small-jump cutoff shrinks
-- statement:
--   Dominated convergence removes the cutoff at zero whenever the jump integrand vanishes there.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.shrinkingJumpCutoffIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure ℝ) (f : ℝ → E) (hf : Integrable f ν) (h0 : f 0=0) :
    Tendsto (fun n : ℕ => ∫ z in {z : ℝ | 1/((n:ℝ)+1)≤|z|},f z ∂ν)
      atTop (𝓝 (∫ z, f z ∂ν)) := by sorry
