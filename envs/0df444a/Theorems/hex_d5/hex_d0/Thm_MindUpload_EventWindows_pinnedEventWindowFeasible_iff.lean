-- Prove2me | Theorems.hex_d5.hex_d0.Thm_MindUpload_EventWindows_pinnedEventWindowFeasible_iff
-- name    : MindUpload.EventWindows.pinnedEventWindowFeasible_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T18:38:56.898286+00:00
-- url     : https://prove2.me/theorems/d5d0c840-70d4-5162-95c3-911823aa7c31
-- title:
--   Exact feasible times for a designated spike under ordered timing windows and minimum spacing
-- statement:
--   Consider a synthetic spike-reconstruction benchmark on an integer time grid. The order and number $n\ge 1$ of events are given, and event $i$ lies in a closed window $[l_i,u_i]$ for $0\le i<n$. Consecutive event times must be at least $d\ge0$ time units apart. Fix $0\le k<n$ and a proposed integer time $v$ for event $k$.
--
--   Show that a feasible event sequence with $t_k=v$ exists if and only if all three families of inequalities hold:
--   $$\begin{aligned}
--   l_i+(j-i)d&\le u_j &&(0\le i\le j<n),\\
--   l_i+(k-i)d&\le v &&(0\le i\le k),\\
--   v+(j-k)d&\le u_j &&(k\le j<n).
--   \end{aligned}$$
--   For formalization, subtract $id$ from every time at index $i$, so that minimum spacing becomes monotonicity. The sequence can be extended beyond the finite list by continuing with spacing $d$; only the first $n$ times have observation constraints.
--
--   This is motivated by the public research guide's second experiment (R03–R04), which proposes testing timing loss on synthetic data with known spikes. The windows and known event correspondence are assumed inputs to this question. The result does not recover an unknown spike count or assert a physiological or optical observation model.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Monotone.Basic

namespace MindUpload.EventWindows

theorem pinnedEventWindowFeasible_iff
    (n k : ℕ) (hk : k < n) (l u : ℕ → ℤ)
    (d : ℤ) (_hd : 0 ≤ d) (v : ℤ) :
    let L : ℕ → ℤ := fun i => l i - (i : ℤ)*d
    let U : ℕ → ℤ := fun j => u j - (j : ℤ)*d
    let w := v - (k : ℤ)*d
    (∃ t : ℕ → ℤ, Monotone (fun i => t i - (i : ℤ)*d) ∧
      (∀ i < n, l i ≤ t i ∧ t i ≤ u i) ∧ t k = v) ↔
      (∀ i j, i ≤ j → j < n → L i ≤ U j) ∧
      (∀ i ≤ k, L i ≤ w) ∧
      (∀ j, k ≤ j → j < n → w ≤ U j) := by sorry

end MindUpload.EventWindows
