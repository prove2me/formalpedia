-- Prove2me | Theorems.hex_a3.hex_2a.Thm_SpeedScaling_AVR_exists_min_allocation
-- name    : SpeedScaling.AVR.exists_min_allocation
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T09:10:44.701692+00:00
-- url     : https://prove2.me/theorems/a32ad634-80d3-5211-9eaa-fa265b984009
-- title:
--   Existence of an energy-minimizing work allocation
-- statement:
--   With the partition as above, the set of nonnegative allocations $w$ supported on cells inside the job windows with $\sum_i w_{ji}=R_j$ is nonempty and compact, and $w\mapsto\sum_i(\sum_j w_{ji})^2/(\tau_{i+1}-\tau_i)$ is continuous, so a minimizer exists.
-- source:
--   child lemma of SpeedScaling.AVR.exists_optimal

import Definitions.hex_06.hex_07.Def_SpeedScaling_AVR_Model
set_option autoImplicit false
open SpeedScaling.AVR

theorem SpeedScaling.AVR.exists_min_allocation
    {n m : ℕ} (J : Instance n) (τ : Fin (m + 1) → ℝ) (hτ : StrictMono τ)
    (h0 : τ 0 = J.t0) (h1 : τ (Fin.last m) = J.t1)
    (hrefa : ∀ j, ∃ i, τ i = J.a j) (hrefb : ∀ j, ∃ i, τ i = J.b j) :
    ∃ w : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ w j i) ∧
      (∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0) ∧
      (∀ j, ∑ i, w j i = J.R j) ∧
      ∀ w' : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ w' j i) →
        (∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w' j i = 0) →
        (∀ j, ∑ i, w' j i = J.R j) →
        ∑ i : Fin m, (∑ j, w j i) ^ 2 / (τ i.succ - τ i.castSucc) ≤ ∑ i : Fin m, (∑ j, w' j i) ^ 2 / (τ i.succ - τ i.castSucc) := by sorry
