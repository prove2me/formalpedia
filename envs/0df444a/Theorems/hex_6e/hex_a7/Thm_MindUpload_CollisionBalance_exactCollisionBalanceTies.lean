-- Prove2me | Theorems.hex_6e.hex_a7.Thm_MindUpload_CollisionBalance_exactCollisionBalanceTies
-- name    : MindUpload.CollisionBalance.exactCollisionBalanceTies
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T20:47:33.198046+00:00
-- url     : https://prove2.me/theorems/6ea7dd55-5663-594d-aeb0-51a282573d9e
-- title:
--   Exact optimality and tie certificates for a binary follow-up on model collisions
-- statement:
--   The Distributed Mind Uploading project counts pairs of synthetic models that yield equal outputs. Consider a benchmark design with $n$ classes defined by the first test's output, of sizes $c_i$. An idealized second test can partition the $c_i$ models in each class into $k_i$ positive and $c_i-k_i$ negative results, subject to a fixed total number of positives. The design may choose any integer allocation $0\le k_i\le c_i$ with that total. A pair remains indistinguishable precisely if it belongs to the same first-test class and gives the same binary result.
--
--   The objective $F(k)$ is twice the number of remaining unordered pairs:
--   $$
--   F(k)=\sum_i\big[k_i(k_i-1)+(c_i-k_i)(c_i-k_i-1)\big].
--   $$
--   Prove that an allocation $k$ minimizes $F$ among all feasible allocations with the same total if and only if there is a single integer $\lambda$ satisfying both conditions:
--   - For every $i$ with $k_i>0$, $2k_i-c_i-1\le\lambda$.
--   - For every $j$ with $k_j<c_j$, $\lambda\le2k_j-c_j+1$.
--
--   For a certificate $\lambda$, prove that a feasible alternative with the same total is tied with $k$ exactly when every count either stays fixed, increases by one at a class with $\lambda=2k_i-c_i+1$, or decreases by one at a class with $\lambda=2k_i-c_i-1$. Thus the certificate also identifies every indistinguishability-optimal design in terms of its class counts.
--
--   This is an optimality certificate for designable binary outcomes, including zero-size and fully assigned classes. It gives a best-case benchmark under these freedoms, not a guarantee that a specific physical or computational probe can realize the optimal allocation.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Finset.Max
open scoped BigOperators

namespace MindUpload.CollisionBalance

theorem exactCollisionBalanceTies (n : ℕ) (c k : Fin n → ℤ)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ c i) :
    let F : (Fin n → ℤ) → ℤ := fun v =>
      ∑ i, (v i * (v i - 1) + (c i-v i)*(c i-v i-1))
    (∀ v : Fin n → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ c i) →
      (∑ i, v i) = (∑ i, k i) → F k ≤ F v) ↔
    ∃ lam : ℤ, (∀ i, 0 < k i → 2*k i-c i-1 ≤ lam) ∧
      (∀ j, k j < c j → lam ≤ 2*k j-c j+1) ∧
      ∀ v : Fin n → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ c i) →
        (∑ i, v i) = (∑ i, k i) →
        (F v = F k ↔ ∀ i, v i = k i ∨
          (v i = k i + 1 ∧ lam = 2*k i-c i+1) ∨
          (v i = k i - 1 ∧ lam = 2*k i-c i-1)) := by sorry

end MindUpload.CollisionBalance
