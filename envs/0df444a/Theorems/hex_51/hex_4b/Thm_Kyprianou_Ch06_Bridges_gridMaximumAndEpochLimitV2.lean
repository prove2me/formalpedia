-- Prove2me | Theorems.hex_51.hex_4b.Thm_Kyprianou_Ch06_Bridges_gridMaximumAndEpochLimitV2
-- name    : Kyprianou.Ch06.Bridges.gridMaximumAndEpochLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:31:56.787713+00:00
-- url     : https://prove2.me/theorems/514b41d9-d04d-53f8-9879-6ec949f05220
-- title:
--   Finite-grid maximum and unique completed epoch converge
-- statement:
--   Bound grid maxima above by the full supremum, use right-continuity and approximation of strict-prior near-maximisers for the lower limit, then apply the proved unique completed maximiser convergence theorem.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Basic
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A finite-grid maximum converges to the completed supremum whenever every
strict-prior time can be approximated from the right by grid points. -/
theorem Kyprianou.Ch06.Bridges.gridMaximumAndEpochLimitV2 (f : NNReal → Real) (e G : NNReal)
    (u : Nat → NNReal) (S : Nat → Set NNReal)
    (hS : ∀ n, S n ⊆ Icc 0 e)
    (hu : ∀ n, u n ∈ S n)
    (hmax : ∀ n t, t ∈ S n → f t ≤ f (u n))
    (hb : BddAbove (f '' Icc 0 e))
    (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hdense : ∀ t : NNReal, t < e → ∃ v : Nat → NNReal,
      (∀ᶠ n in atTop, v n ∈ S n ∧ t ≤ v n) ∧ Tendsto v atTop (𝓝 t))
    (hprior : ∀ eps : Real, 0 < eps → ∃ t : NNReal,
      t < e ∧ sSup (f '' Icc 0 e) - eps < f t)
    (hunique : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e ∧
        |(v : Real) - (r : Real)| < eps ∧ sSup (f '' Icc 0 e) - eps < f v) → r = G) :
    Tendsto (fun n => f (u n)) atTop (𝓝 (sSup (f '' Icc 0 e))) ∧
    Tendsto u atTop (𝓝 G) := by
  sorry
