-- Prove2me | Theorems.hex_d1.hex_24.Thm_QuantumOnePCA369_PauliPCA_noise_budget_choice_of_M
-- name    : QuantumOnePCA369.PauliPCA.noise_budget_choice_of_M
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:03:38.613116+00:00
-- url     : https://prove2.me/theorems/d1249a2d-9854-58f0-9e17-9cda162e1000
-- title:
--   Choice of $M$: $\frac k\Delta\sum_\ell a_\ell\le\varepsilon$ (end of the proof of Lemma 4.3)
-- statement:
--   Let $n\in\mathbb N$, $k,L\ge0$ and $M,\Delta,\varepsilon>0$. Suppose the normalized tomography errors $a_\ell$ of the $n$ layers satisfy the Lemma 3.7 bound
--
--   $$a_\ell\le\frac{1728\,kL}M\qquad(\ell<n),$$
--
--   and the number of samples per block satisfies
--
--   $$M\ \ge\ \frac{1728\,k^2nL}{\Delta\varepsilon}.$$
--
--   Then the accumulated noise contribution to the infidelity is at most $\varepsilon$:
--
--   $$\frac k\Delta\sum_{\ell<n}a_\ell\ \le\ \varepsilon .$$
--
--   This is the last step of the proof of Lemma 4.3 ("the claim follows by choice of $M$"). The infidelity bound contains the noise term $\frac k\Delta\sum_\ell\sum_s\|\xi_s\|^2/\operatorname{tr}(\cdot)$, and the sample size $M$ of Algorithm 4 is chosen to make this term at most $\varepsilon$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), end of the proof of Lemma 4.3 (p. 17): "By our choice of $p$ and $k$, $1-|\langle\psi|\hat\psi\rangle|^2\lesssim\varepsilon+\frac k\Delta\sum_{\ell=0}^{\ell_0-1}\sum_{s:\operatorname{tr}(\cdot)\ge p/2^\ell}\frac{\|\xi_s\|^2_\infty}{\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)}\lesssim\varepsilon+\frac{k^2n^3\log(n^2k/(\Delta\varepsilon\delta))}{\Delta M}$. The claim follows by choice of $M$ in Algorithm 4."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem noise_budget_choice_of_M :
    ∀ (n : ℕ) (k L M Δ ε : ℝ) (a : ℕ → ℝ), 0 ≤ k → 0 ≤ L → 0 < M → 0 < Δ → 0 < ε → (∀ ℓ, ℓ < n → a ℓ ≤ 1728 * k * L / M) → 1728 * k ^ 2 * n * L / (Δ * ε) ≤ M → k / Δ * ∑ ℓ ∈ Finset.range n, a ℓ ≤ ε := by sorry

end QuantumOnePCA369.PauliPCA
