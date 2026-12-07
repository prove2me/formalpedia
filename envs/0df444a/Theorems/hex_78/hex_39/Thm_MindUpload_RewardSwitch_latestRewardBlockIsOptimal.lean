-- Prove2me | Theorems.hex_78.hex_39.Thm_MindUpload_RewardSwitch_latestRewardBlockIsOptimal
-- name    : MindUpload.RewardSwitch.latestRewardBlockIsOptimal
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T16:32:37.666396+00:00
-- url     : https://prove2.me/theorems/783991e0-b050-5b65-9ce0-435bd44e8d02
-- title:
--   An optimal single-switch reward probe for two fixed learning rates
-- statement:
--   Research task R06 proposes comparing learning rules on held-out changes in reward. Consider two synthetic scalar learners following the update $x_{t+1}=(1-g)x_t+g u_t$, with common zero initial state, known rates $0<b<a<1$, and a common binary reward sequence $u_t\in\{0,1\}$ of length $n$. Only the terminal response is used to compare learners. Let $T\subseteq\{0,\dots,n-1\}$ contain the lags of rewarded trials, with lag zero being the last trial. The terminal response of the faster learner minus that of the slower learner is
--   $$
--    \Delta(T)=\sum_{j\in T}\left[a(1-a)^j-b(1-b)^j\right].
--   $$
--   Prove that some $k\in\{0,\dots,n\}$ attains the largest possible gap by rewarding precisely the last $k$ trials:
--   $$
--    \Delta(\{0,\dots,k-1\})=(1-b)^k-(1-a)^k
--    \quad\text{and}\quad
--    \Delta(T)\le(1-b)^k-(1-a)^k\ \text{for every }T.
--   $$
--   For example, with $a=3/5$, $b=1/5$ and five trials, rewarding just the final two gives the optimal gap $12/25$. In contrast with comparing only full-length all-reward and no-reward blocks, allowing a single switch can retain a larger contrast on a long trial sequence.
--
--   The scalar update is an error-correction model motivated by the Rescorla–Wagner rule (1972), not a claim about the best biological protocol. Rates and initial state are fixed and known, there is no reward-count constraint or observation noise, and there is no intermediate adaptive probing.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MindUpload.RewardSwitch

theorem latestRewardBlockIsOptimal (n : ℕ) (fast slow : ℝ)
    (hs : 0 < slow) (hfs : slow < fast) (hf : fast < 1) :
    let weight : ℕ → ℝ := fun j => fast * (1-fast)^j - slow * (1-slow)^j
    ∃ k : ℕ, k ≤ n ∧
      (∑ j ∈ Finset.range k, weight j) = (1-slow)^k - (1-fast)^k ∧
      ∀ T ⊆ Finset.range n, (∑ j ∈ T, weight j) ≤ (1-slow)^k - (1-fast)^k := by sorry

end MindUpload.RewardSwitch
