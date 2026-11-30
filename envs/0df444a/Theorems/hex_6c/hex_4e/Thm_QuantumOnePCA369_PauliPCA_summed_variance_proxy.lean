-- Prove2me | Theorems.hex_6c.hex_4e.Thm_QuantumOnePCA369_PauliPCA_summed_variance_proxy
-- name    : QuantumOnePCA369.PauliPCA.summed_variance_proxy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:55.206146+00:00
-- url     : https://prove2.me/theorems/6c4ed99c-2729-5126-8c4b-d902dde16454
-- title:
--   $\sum_{t_s\ge p}\beta_s^2/t_s\le6k$ (proof of Lemma 3.7)
-- statement:
--   Let $S$ be a set of $2^\ell$ blocks with masses $t_s\ge0$, $\sum_{s\in S}t_s\le1$, and let $k\ge0$ and $p>0$. Then
--
--   $$\sum_{s\in S:\ t_s\ge p}\frac{3k\bigl(t_s^2+t_s/2^\ell\bigr)}{t_s}\ \le\ 6k .$$
--
--   In the proof of Lemma 3.7, $t_s=\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$ and $3k(t_s^2+t_s/2^\ell)=\beta_s^2$ is the variance proxy of block $s$ (Lemma 3.6). The squared error of block $s$ is $\lesssim\beta_s^2\log(\cdot)/M$, so after dividing by the block mass $t_s$ and summing over the blocks of mass at least $p_\ell$, the total relative error is $O(k\log(\cdot)/M)$. This is the step "the claim follows by summing".
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.7 (p. 12): "In the second line we used $p_\ell\le1/2$ and $\frac{\beta^2_{\max}}{\beta^2_{\min}}\le\frac{8}{p_\ell^2+p_\ell/2^\ell}\le\frac{8\cdot2^\ell}{p_\ell^2}$. The claim follows by summing." Algorithm 3, line 1: $\beta^2_{\min}=3k(p_\ell^2+p_\ell/2^\ell)$, $\beta^2_{\max}=24k$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem summed_variance_proxy :
    ∀ {S : Type} [Fintype S] (k p : ℝ) (ℓ : ℕ), 0 ≤ k → 0 < p → Fintype.card S = 2 ^ ℓ → ∀ (t : S → ℝ), (∀ s, 0 ≤ t s) → ∑ s, t s ≤ 1 → ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), 3 * k * (t s ^ 2 + t s / 2 ^ ℓ) / t s ≤ 6 * k := by sorry

end QuantumOnePCA369.PauliPCA
