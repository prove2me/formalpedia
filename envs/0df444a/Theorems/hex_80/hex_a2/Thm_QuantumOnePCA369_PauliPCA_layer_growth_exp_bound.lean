-- Prove2me | Theorems.hex_80.hex_a2.Thm_QuantumOnePCA369_PauliPCA_layer_growth_exp_bound
-- name    : QuantumOnePCA369.PauliPCA.layer_growth_exp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:13:07.729458+00:00
-- url     : https://prove2.me/theorems/80a2e9e5-030c-53bc-90c0-fcf3af783e24
-- title:
--   $(1+c/k)^{\ell_0}\le e^{cn/k}$ for $\ell_0\le n$ (Lemma 4.3)
-- statement:
--   Let $c\ge0$, $k>0$, and let $L\le n$ be natural numbers. Then
--
--   $$\Big(1+\frac ck\Big)^{L}\le e^{cn/k}\qquad\text{and}\qquad c\Big(1+\frac ck\Big)^{L-1}\le c\,e^{cn/k}.$$
--
--   In the proof of Lemma 4.3, unrolling the layer recursion (5) over the $\ell_0\le n$ layers multiplies the error by $(1+c/k)$ per layer; this bound converts the accumulated factors $(1+c/k)^{\ell_0-1}$ and $c(1+c/k)^{\ell_0-2}$ into the single factor $c\,e^{cn/k}$, which is $O(1)$ once $k\ge n$.
--
--   **Formalization Note** $L-1$ is truncated subtraction on $\mathbb N$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "By induction and (6), $\|(I-\tilde\Pi_\emptyset)|\psi\rangle\|_2^2\le(1+\frac ck)^{\ell_0-1}\sum\dots+c(1+\frac ck)^{\ell_0-2}\sum\dots\le ce^{cn/k}\Big(\frac{np}{\lambda}+\frac{n\eta}{\lambda k}+\dots\Big)$", using $\ell_0\le n$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem layer_growth_exp_bound :
    ∀ (c k : ℝ) (L n : ℕ), 0 ≤ c → 0 < k → L ≤ n → (1 + c / k) ^ L ≤ Real.exp (c * n / k) ∧ c * (1 + c / k) ^ (L - 1) ≤ c * Real.exp (c * n / k) := by sorry

end QuantumOnePCA369.PauliPCA
