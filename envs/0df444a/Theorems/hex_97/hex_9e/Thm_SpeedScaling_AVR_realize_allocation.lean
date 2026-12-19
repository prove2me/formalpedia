-- Prove2me | Theorems.hex_97.hex_9e.Thm_SpeedScaling_AVR_realize_allocation
-- name    : SpeedScaling.AVR.realize_allocation
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T09:10:32.778027+00:00
-- url     : https://prove2.me/theorems/979e5df1-1551-505b-9e82-9e9a8030aa4d
-- title:
--   Realizing a work allocation as a feasible schedule
-- statement:
--   Let $t_0=\tau_0<\dots<\tau_m=t_1$ be a partition containing all release times $a_j$ and deadlines $b_j$. Let $w_{ji}\ge0$ be work amounts with $w_{ji}=0$ unless $[\tau_i,\tau_{i+1}]\subseteq[a_j,b_j]$ and $\sum_i w_{ji}=R_j$. Then there is a piecewise-constant feasible schedule with energy $\sum_i (\sum_j w_{ji})^2/(\tau_{i+1}-\tau_i)$ (run at constant speed on each cell, serving jobs consecutively).
-- source:
--   child lemma of SpeedScaling.AVR.exists_optimal

import Definitions.hex_06.hex_07.Def_SpeedScaling_AVR_Model
set_option autoImplicit false
open SpeedScaling.AVR

theorem SpeedScaling.AVR.realize_allocation
    {n m : ℕ} (J : Instance n) (τ : Fin (m + 1) → ℝ) (hτ : StrictMono τ)
    (h0 : τ 0 = J.t0) (h1 : τ (Fin.last m) = J.t1)
    (hrefa : ∀ j, ∃ i, τ i = J.a j) (hrefb : ∀ j, ∃ i, τ i = J.b j)
    (w : Fin n → Fin m → ℝ)
    (hw0 : ∀ j i, 0 ≤ w j i)
    (hwin : ∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0)
    (hsum : ∀ j, ∑ i, w j i = J.R j) :
    ∃ S : Schedule n, IsSchedule J S ∧ Feasible J S ∧
      energy (fun x : ℝ => x ^ 2) J S = ∑ i : Fin m, (∑ j, w j i) ^ 2 / (τ i.succ - τ i.castSucc) := by sorry
