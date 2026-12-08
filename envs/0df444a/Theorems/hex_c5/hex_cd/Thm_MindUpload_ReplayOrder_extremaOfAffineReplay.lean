-- Prove2me | Theorems.hex_c5.hex_cd.Thm_MindUpload_ReplayOrder_extremaOfAffineReplay
-- name    : MindUpload.ReplayOrder.extremaOfAffineReplay
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T02:37:26.305329+00:00
-- url     : https://prove2.me/theorems/c5cdef8b-1617-5bca-978c-ca482f08486e
-- title:
--   Exact replay-order extrema for scalar affine updates after a checkpoint
-- statement:
--   The R10 research route calls for save-and-resume tests with feedback and learning. In a scalar toy checkpoint test, take a fixed finite list of events, with one application per event but uncertain processing order. Event $i$ updates the state by $f_i(x)=a_i x+(1-a_i)b_i$, with $0<a_i<1$, so $b_i$ is its fixed point. For an execution order $\pi$, write $X_\pi(x)$ for the final state from checkpoint state $x$.
--
--   Prove the exact characterization of the extremal replays. Both extrema exist, and an order attains the maximum precisely when the sequence of its $b_i$ is nondecreasing. It attains the minimum precisely when its $b_i$ are nonincreasing. These criteria include ties and repeated events. Also prove that for any two replay orders $\pi,\sigma$ of the same list,
--   $$
--    X_\pi(x)-X_\sigma(x)= X_\pi(y)-X_\sigma(y)
--    \qquad\text{for all }x,y\in\mathbb R.
--   $$
--   Thus the full discrepancy between two schedulers from a common state, and in particular the extremal replay spread, can be checked at any one checkpoint value.
--
--   The ordering rule is the strict contraction case of the composition-ordering setting of Kubo, Makino and Sakamoto (ISAAC 2024, doi:10.4230/LIPIcs.ISAAC.2024.44), here used to frame a deterministic restart diagnostic with an initial-state-independent discrepancy. It assumes any event permutation is allowed. It does not model state-dependent event arrivals, duplicate delivery, or vector updates.
-- source:
--   https://mind-upload.com/future.html

import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Chain

namespace MindUpload.ReplayOrder

theorem extremaOfAffineReplay
    (events : List (ℝ × ℝ)) (x₀ : ℝ) (dir : Bool)
    (hg : ∀ e ∈ events, 0 < e.1 ∧ e.1 < 1) :
    let eval := fun (x : ℝ) (ws : List (ℝ × ℝ)) =>
      ws.foldl (fun y e => e.1*y+(1-e.1)*e.2) x
    let optimal := fun ws : List (ℝ × ℝ) =>
      ∀ vs : List (ℝ × ℝ), vs.Perm events →
        if dir then eval x₀ vs ≤ eval x₀ ws else eval x₀ ws ≤ eval x₀ vs
    (∃ ws : List (ℝ × ℝ), ws.Perm events ∧ optimal ws) ∧
    (∀ ws : List (ℝ × ℝ), ws.Perm events →
      (optimal ws ↔ ws.IsChain (fun a b => if dir then a.2 ≤ b.2 else b.2 ≤ a.2))) ∧
    (∀ vs ws : List (ℝ × ℝ), vs.Perm events → ws.Perm events → ∀ x y : ℝ,
      eval x vs - eval x ws = eval y vs - eval y ws) := by sorry

end MindUpload.ReplayOrder
