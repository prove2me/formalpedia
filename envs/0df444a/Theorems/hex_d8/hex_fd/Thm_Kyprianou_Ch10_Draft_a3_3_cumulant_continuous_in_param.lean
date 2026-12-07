-- Prove2me | Theorems.hex_d8.hex_fd.Thm_Kyprianou_Ch10_Draft_a3_3_cumulant_continuous_in_param
-- name    : Kyprianou.Ch10.Draft.a3_3_cumulant_continuous_in_param
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:27:42.726797+00:00
-- url     : https://prove2.me/theorems/d8fdf2a5-0526-5507-940b-f2cbf70dd6a2
-- title:
--   A3-3: cumulant continuous in parameter
-- statement:
--   The extracted cumulant v t theta = -log (laplace Y 1 t theta) is continuous in theta on all of [0,infty), for a conservative continuous-state branching process Y with the HasCumulant extraction as hypothesis.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-3 (Build 9, Phase 1, leaf A3-3): continuity of the extracted cumulant in
the parameter `θ`, on all of `Ici 0` (SCOPE §2 A3-3).

The cumulant is the A3-0d function `u t θ := Real.toNNReal (-log (laplace Y 1 t θ).toReal)`
(the `Real.toNNReal` wrapper is forced by `HasCumulant`'s type
`u : Time → Time → Time`; it is the identity on the value since A3-0a gives
`-log L(1) ≥ 0`).

Proof idea (SCOPE §2): interior `(0,∞)` via the concavity donor
`Grey.actual_cumulant_concave` (8476abe4) + `ConcaveOn.continuousOn_interior`;
at `θ = 0` via dominated convergence on the lintegral
(`tendsto_lintegral_filter_of_dominated_convergence`, bound `1`), using
`ConservativePopulation` for the a.e. finiteness of the paths, so
`L(1,t,θ) → 1` and `v t θ → 0 = v t 0`.

Dependency note: this takes `hu : HasCumulant Y u` as a hypothesis (the A3-0d
conclusion), so it does NOT need A3-1 — the only A3-1 items the proof touches
(`v t 0 = 0`, `0 ≤ v`) follow directly from banked A3-0a. A3-2 applies this
with `hu` supplied by A3-0d. -/

theorem Kyprianou.Ch10.Draft.a3_3_cumulant_continuous_in_param {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y)
    (hu : HasCumulant Y (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)))
    (t : Time) :
    Continuous (fun θ : Time => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) := by
  sorry
