-- Prove2me | Theorems.hex_d7.hex_54.Thm_QuantumOnePCA369_PauliPCA_layer_error_sum
-- name    : QuantumOnePCA369.PauliPCA.layer_error_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:32:37.546862+00:00
-- url     : https://prove2.me/theorems/d7540286-357b-5316-bec8-beaf7e3fbc75
-- title:
--   Layer tomography error $\sum_{t_s\ge p}\|\xi_s\|^2/t_s\le1728kL/M$ (Lemma 3.7)
-- statement:
--   This is the summation step of Lemma 3.7 with explicit constants.
--
--   Let $S$ be a set of $2^\ell$ blocks with masses $t_s\ge0$, $\sum_st_s\le1$, and let $k\ge0$, $p>0$, $L\ge0$ and $M>0$. Let $e_s\ge0$ be the block errors $e_s=\|\xi_s\|_\infty$. Suppose every block of mass at least $p$ satisfies the accuracy bound of Lepskii's method (Lemma 3.2) with the variance proxy of Lemma 3.6:
--
--   $$e_s\le12\sqrt{\frac{2\beta_s^2L}M},\qquad\beta_s^2=3k\Bigl(t_s^2+\frac{t_s}{2^\ell}\Bigr)\qquad(t_s\ge p).$$
--
--   Then
--
--   $$\sum_{s:\ t_s\ge p}\frac{e_s^2}{t_s}\ \le\ \frac{1728\,kL}M .$$
--
--   In Lemma 3.7, $t_s=\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$, $p=p_\ell$, and $L=\log(4dI/\delta)=O((\ell+1)\log(k/p_\ell\delta))$. This gives the layer-$\ell$ tomography error $\sum_s\|\xi_s\|^2/t_s=O(kL/M)$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 3.7 and its proof (pp. 11–12): "By Lemmas 3.2 and 3.6, it holds with probability at least $1-\delta$ that for all $s\in\{0,1\}^\ell$ such that $\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)\ge p_\ell$, $\|\hat\rho_s-(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|^2_\infty\lesssim\frac{\beta_s^2}M\log(\cdots)$ ... The claim follows by summing." Conclusion of Lemma 3.7: $\sum_{s:\operatorname{tr}(\cdot)\ge p_\ell}\frac{\|\xi_s\|^2_\infty}{\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)}\lesssim\frac{k(\ell+1)\log(k/p_\ell\delta)}M$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem layer_error_sum :
    ∀ {S : Type} [Fintype S] (k p L M : ℝ) (ℓ : ℕ), 0 ≤ k → 0 < p → 0 ≤ L → 0 < M → Fintype.card S = 2 ^ ℓ → ∀ (t e : S → ℝ), (∀ s, 0 ≤ t s) → ∑ s, t s ≤ 1 → (∀ s, 0 ≤ e s) → (∀ s, p ≤ t s → e s ≤ 12 * Real.sqrt (2 * (3 * k * (t s ^ 2 + t s / 2 ^ ℓ)) * L / M)) → ∑ s ∈ Finset.univ.filter (fun s => p ≤ t s), e s ^ 2 / t s ≤ 1728 * k * L / M := by sorry

end QuantumOnePCA369.PauliPCA
