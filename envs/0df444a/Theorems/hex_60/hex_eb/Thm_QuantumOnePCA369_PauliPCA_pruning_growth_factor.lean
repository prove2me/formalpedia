-- Prove2me | Theorems.hex_60.hex_eb.Thm_QuantumOnePCA369_PauliPCA_pruning_growth_factor
-- name    : QuantumOnePCA369.PauliPCA.pruning_growth_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:59:55.145967+00:00
-- url     : https://prove2.me/theorems/60ebef77-c0a1-5331-ae9d-9d4f314d2e19
-- title:
--   $(1+c/k)^\ell\le e^{cn/k}\le e^c$ for $\ell\le n\le k$ (proof of Lemma 4.3)
-- statement:
--   Let $c\ge0$, $k>0$ and $\ell\le n$. Then
--
--   $$\Bigl(1+\frac ck\Bigr)^\ell\le e^{cn/k},$$
--
--   and if moreover $k\ge n$, then $(1+c/k)^\ell\le e^c$.
--
--   In the proof of Lemma 4.3, unrolling the per-layer pruning recursion (5) over at most $n$ layers multiplies the error by $(1+c/k)$ per layer. Since Algorithm 4 takes $k\ge n$, the accumulated factor is at most the absolute constant $e^c$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "By induction and (6), $\|(I-\tilde\Pi_\emptyset)|\psi\rangle\|_2^2\le(1+\frac ck)^{\ell_0-1}\sum\cdots+c(1+\frac ck)^{\ell_0-2}\sum\cdots\le ce^{cn/k}(\cdots)$." and (p. 17) "In the second and third lines, we used $k\ge1/\Delta\vee n$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem pruning_growth_factor :
    ∀ (c k : ℝ) (n ℓ : ℕ), 0 ≤ c → 0 < k → ℓ ≤ n → (1 + c / k) ^ ℓ ≤ Real.exp (c * n / k) ∧ ((n : ℝ) ≤ k → (1 + c / k) ^ ℓ ≤ Real.exp c) := by sorry

end QuantumOnePCA369.PauliPCA
