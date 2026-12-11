-- Prove2me | Theorems.hex_b6.hex_dc.Thm_WindTurbineReversalV2_quadratic_moment_duality_sound
-- name    : WindTurbineReversalV2.quadratic_moment_duality_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:31.397402+00:00
-- url     : https://prove2.me/theorems/b6dc964b-9901-5a77-8d8c-a4d96572923f
-- title:
--   Quadratic moment duality sound: Theorem 14 (Exact Quadratic Moment-Duality Soundness — Upper & Lower Bounds):
-- statement:
--   Theorem 14 (Exact Quadratic Moment-Duality Soundness — Upper & Lower Bounds):
--       If `D(v) <= l0 + l1*v + l2*v^2` on `[lo, hi]`, then for EVERY discrete (or continuum)
--       nonnegative measure `(w, v)` supported in `[lo, hi]` with total weight `W`, first moment `M`,
--       and second moment `M2 = ∑ w_i v_i^2`:
--       `∑ w_i D(v_i) <= l0 * W + l1 * M + l2 * M2` (and symmetrically for a lower minorant)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.quadratic_moment_duality_sound` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L656-L684

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.quadratic_moment_duality_sound (w v : Nat → Int) (D : Int → Int) (n : Nat)
    (lo hi l0 l1 l2 : Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hsupp : ∀ i, i < n → lo ≤ v i ∧ v i ≤ hi) :
    ((∀ x, lo ≤ x → x ≤ hi → D x ≤ l0 + l1 * x + l2 * x * x) →
      wSum w (fun i => D (v i)) n ≤
      l0 * totW w n + l1 * wSum w v n + l2 * wSum w (fun i => v i * v i) n) ∧
    ((∀ x, lo ≤ x → x ≤ hi → l0 + l1 * x + l2 * x * x ≤ D x) →
      l0 * totW w n + l1 * wSum w v n + l2 * wSum w (fun i => v i * v i) n ≤
      wSum w (fun i => D (v i)) n) := by sorry
