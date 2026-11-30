-- Prove2me | Theorems.hex_72.hex_71.Thm_FoundationsML_ModelSelection_srm_inverse_square_sum_le_two
-- name    : FoundationsML.ModelSelection.srm_inverse_square_sum_le_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:42:34.498096+00:00
-- url     : https://prove2.me/theorems/72713bea-6aae-4abc-b55a-e56c39be3e48
-- title:
--   $\sum_{k\ge1}1/k^2=\pi^2/6\le2$ (SRM union-bound constant)
-- statement:
--   The series of inverse squares converges, and its sum is at most $2$:
--   $$\sum_{k=1}^{\infty}\frac1{k^2}=\frac{\pi^2}{6}\le2.$$
--
--   This is the constant in the countable union bound of the structural risk minimization guarantee (Theorem 4.2). The failure probability of the uniform deviation bound for $H_k$ is weighted by $1/k^2$. Summing over $k\ge1$ multiplies the per-class failure probability $e^{-m\varepsilon^2/2}$ by at most $2$ (Eq. 4.5), which, combined with the fixed-hypothesis Hoeffding term, yields the $\log(3/\delta)$ in the final bound.
--
--   **Formalization Note.** The series is indexed by $n\ge0$ with term $1/(n+1)^2$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67, Eq. (4.5) (uses sum_k 1/k^2 = pi^2/6)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The constant in the SRM union bound (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, proof of Theorem 4.2, Eq. (4.5)): `∑_{k ≥ 1} 1/k² = π²/6 ≤ 2`. -/
theorem srm_inverse_square_sum_le_two : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ∧
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by sorry

end FoundationsML.ModelSelection
