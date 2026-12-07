-- Prove2me | Theorems.hex_ce.hex_2e.Thm_Kyprianou_Ch10_Draft_a3_2_cumulant_continuous_in_time
-- name    : Kyprianou.Ch10.Draft.a3_2_cumulant_continuous_in_time
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:31:43.974131+00:00
-- url     : https://prove2.me/theorems/ce2eac20-ba88-5cc4-919d-5d4da5f13c86
-- title:
--   The extracted branching cumulant is continuous in time
-- statement:
--   For a conservative continuous-state branching process, the cumulant v(t,theta) = -log L(1,t,theta), viewed as a nonnegative real, is continuous in t on [0, infinity) for every theta, assuming continuity in theta.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-2 (Build 9, Phase 1, leaf A3-2): the extracted cumulant
`v t θ := Real.toNNReal (-log (laplace Y 1 t θ).toReal)` is continuous in `t`
on `Ici 0`, for every `θ`. The `Real.toNNReal` wrapper is forced by
`HasCumulant`'s type `u : Time → Time → Time` (same repair as A3-0d).
Hypothesis `hθ` is the A3-3 conclusion (continuity of `θ ↦ v t θ`), stated
explicitly: A3-2 needs it for right-continuity at `t > 0` and A3-3 is not yet
built, so A3-2 is blocked-on-A3-3 as a hypothesis, NOT blocked-on-A3-1
(`u 0 θ = θ` comes from the `branching_cumulant_start` donor applied to the
banked A3-0d `HasCumulant`; `v t 0 = 0` from A3-0a's `laplace · · 0 = 1`).
Proof (see RUN_LOG.md): at `t = 0` the start donor; at `t > 0` from the right
via the composition donor + `hθ` + start donor; at `t > 0` from the left via a
concavity squeeze (`actual_cumulant_concave` slope bounds + θ-monotonicity),
`|v (t₀-h) θ - v t₀ θ| ≤ v t₀ θ · |θ / v h θ - 1| → 0`. -/

theorem Kyprianou.Ch10.Draft.a3_2_cumulant_continuous_in_time {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y)
    (hθ : ∀ t : Time, Continuous (fun θ : Time => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal))) :
    ∀ θ : Time, ContinuousOn (fun t : Time => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) (Set.Ici 0) := by
  sorry
