-- Prove2me | Theorems.hex_76.hex_36.Thm_Kyprianou_Ch10_Draft_a3_1_cumulant_api
-- name    : Kyprianou.Ch10.Draft.a3_1_cumulant_api
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T10:27:26.715299+00:00
-- url     : https://prove2.me/theorems/76363aba-fe26-5269-937b-dfd507569bce
-- title:
--   A3-1 cumulant API (v(0,θ)=θ, v(t,0)=0, 0≤v, monotone in θ, repackaged ũ)
-- statement:
--   The cumulant API for v t θ := toNNReal(-log (laplace Y 1 t θ).toReal): v(0,θ)=θ, v(t,0)=0 under ConservativePopulation, 0≤v, v monotone in θ, and the repackaged ũ : ℝ → Time → ℝ with ũ 0 θ = θ.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-1 (Build 9, Phase 1, leaf A3-1; SCOPE §2, §7 step 2): the cumulant API
for `v t θ := Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)` (the
toNNReal form forced by `HasCumulant`'s `u : Time → Time → Time`; SCOPE §2's
shorthand without the wrapper is ill-typed — see a3-0's `stmt_0d_literal`).
  (1) `v 0 θ = θ` (from `starts_at`: `process 0 = 1` a.s. under `law 1`);
  (2) `v t 0 = 0` (from A3-0a's `laplace Y x t 0 = 1`, conservative case);
  (3) `0 ≤ v t θ` (trivial in `ℝ≥0`, recorded for the API);
  (4) `v t` monotone in `θ` (`expNegMass` antitone in `θ`, lintegral monotone);
  (5) the repackaged `ũ : ℝ → Time → ℝ` (`ũ t θ = (v t.toNNReal θ : ℝ)` for
  `t ≥ 0`, `ũ t θ = θ` for `t < 0`, so `ũ 0 θ = θ`) — the form
  `HasCumulantODE` consumes (SCOPE §0). Depends only on A3-0a (bounds +
  `θ = 0` value) and A3-0d (for the `v` definition, via its statement form);
  no continuity or derivative input. Falsify-first: `falsify_a3_1.py`. -/

theorem Kyprianou.Ch10.Draft.a3_1_cumulant_api {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) :
    (∀ θ : Time, Real.toNNReal (-Real.log (laplace Y 1 0 θ).toReal) = θ) ∧
    (∀ t : Time, Real.toNNReal (-Real.log (laplace Y 1 t 0).toReal) = 0) ∧
    (∀ t θ : Time, 0 ≤ Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) ∧
    (∀ t : Time, Monotone (fun θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal))) ∧
    (∃ ũ : ℝ → Time → ℝ, (∀ θ : Time, ũ 0 θ = (θ : ℝ)) ∧
      (∀ (t : ℝ) (θ : Time), 0 ≤ t →
        ũ t θ = (Real.toNNReal (-Real.log (laplace Y 1 t.toNNReal θ).toReal) : ℝ)) ∧
      (∀ (t : ℝ) (θ : Time), t < 0 → ũ t θ = (θ : ℝ))) := by
  sorry
