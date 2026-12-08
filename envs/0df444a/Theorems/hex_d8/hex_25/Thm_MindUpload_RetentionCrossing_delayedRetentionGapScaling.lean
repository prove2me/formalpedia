-- Prove2me | Theorems.hex_d8.hex_25.Thm_MindUpload_RetentionCrossing_delayedRetentionGapScaling
-- name    : MindUpload.RetentionCrossing.delayedRetentionGapScaling
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T01:10:56.633543+00:00
-- url     : https://prove2.me/theorems/d825e1c4-6733-5782-bab2-5dba5ea040c2
-- title:
--   A sharp persistence bound for a recall advantage with separated decay rates
-- statement:
--   The ENGRAM notebook asks what a comparison of two learning strategies at a short delay can tell us about a later comparison. Consider a simplified discrete-time model in which both strategies are mixtures of geometric retention factors. Combine terms with identical factors and subtract the second strategy from the first. The resulting gap is
--   $$
--   D(t)=\sum_i a_i r_i^t-\sum_j b_j q_j^t,
--   $$
--   where all weights are nonnegative. The positive terms are supported on the slower-decaying factors $r_i$, and the negative terms on the faster-decaying factors $q_j$: for some pivot $0<\rho\le 1$, assume $0\le q_j\le\rho\le r_i\le 1$.
--
--   For any whole-number delays $t,k\ge0$, prove the bound
--   $$
--    D(t+k)\ge\rho^k D(t).
--   $$
--   In particular, a positive gap cannot later become zero or negative, even though it need not grow in magnitude. The bound can be attained when all active factors equal $\rho$. Thus an observed change back to a disadvantage rules out this ordered-sign version of the model under exact measurements. The separation assumption concerns the signs of the net coefficients, not the rate support of each strategy before subtraction. This is a deterministic implication of the specified toy model, not an estimate or a claim about human memory, measurement noise, or actual long-term retention.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

namespace MindUpload.RetentionCrossing

open scoped BigOperators

theorem delayedRetentionGapScaling
    {I J : Type*} [Fintype I] [Fintype J]
    (a r : I → ℝ) (b q : J → ℝ) (ρ : ℝ) (t k : ℕ)
    (hρ : 0 < ρ) (_hρmax : ρ ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ i, ρ ≤ r i) (_hrmax : ∀ i, r i ≤ 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq : ∀ j, q j ≤ ρ) :
    ρ^k * ((∑ i, a i * (r i)^t) - (∑ j, b j * (q j)^t)) ≤
      (∑ i, a i * (r i)^(t+k)) - (∑ j, b j * (q j)^(t+k)) := by sorry

end MindUpload.RetentionCrossing
