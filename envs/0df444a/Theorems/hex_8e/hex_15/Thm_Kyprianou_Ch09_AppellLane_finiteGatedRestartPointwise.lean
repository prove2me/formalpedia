-- Prove2me | Theorems.hex_8e.hex_15.Thm_Kyprianou_Ch09_AppellLane_finiteGatedRestartPointwise
-- name    : Kyprianou.Ch09.AppellLane.finiteGatedRestartPointwise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:02:05.455481+00:00
-- url     : https://prove2.me/theorems/8e1500df-8c89-5585-9870-b0ba52b3c4e5
-- title:
--   Finite-horizon weak-passage payoff identity
-- statement:
--   On a finite observation interval, the running supremum of the residual path after a finite stop, translated by the stopped position, is at most the whole running supremum. Consequently a nonnegative increasing test, killed at nonsurvival, is majorized by the whole-path test. At the actual first weak passage, provided the observation time does not tie the passage time and the supremum threshold is equivalent to passage by the horizon, the gated residual test agrees with the whole-path test gated at the threshold. This last identity needs neither monotonicity nor sign restrictions on the test.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.9 (supporting lemma).

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_c8.hex_42.Thm_Kyprianou_Ch09_AppellLane_supResidualGeometry
import Mathlib.Algebra.Order.Hom.Basic
set_option autoImplicit false
open Set
open scoped NNReal

/-- On a finite-horizon path, any inherited suffix is bounded by the full
observed maximum. At the weak passage time it computes its full tested value
on the hitting event, provided the clock does not equal the stop. -/

theorem Kyprianou.Ch09.AppellLane.finiteGatedRestartPointwise {R : Type*} [Zero R] [Preorder R]
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hG : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (f : ℝ≥0 → ℝ) (hf : f 0 = 0)
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddAbove (f '' Iic t))
    (τ : WithTop ℝ≥0) (T : ℝ≥0) (x : ℝ) :
    let t := τ.untopD (0 : ℝ≥0)
    let D := fun s : ℝ≥0 => f (t+s) - f t
    let S := x + G (f,(T : WithTop ℝ≥0))
    let Y := x + f t + G (D,((T : WithTop ℝ≥0)-(t : WithTop ℝ≥0)))
    (∀ g : ℝ → R, (∀ u, 0 ≤ g u) → Monotone g →
      (if τ < (T : WithTop ℝ≥0) then g Y else 0) ≤ g S) ∧
    ∀ (g : ℝ → R) (a : ℝ),
      sInf {v : WithTop ℝ≥0 | ∃ s : ℝ≥0, a - x ≤ f s ∧ v = (s : WithTop ℝ≥0)} = τ →
      (a ≤ S ↔ τ ≤ (T : WithTop ℝ≥0)) → τ ≠ (T : WithTop ℝ≥0) →
      (if τ < (T : WithTop ℝ≥0) then g Y else 0) = (if a ≤ S then g S else 0) := by sorry
