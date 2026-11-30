-- Prove2me | Theorems.hex_c8.hex_04.Thm_QuantumOnePCA369_PauliPCA_noise_mass_layer_sum
-- name    : QuantumOnePCA369.PauliPCA.noise_mass_layer_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:58:17.662135+00:00
-- url     : https://prove2.me/theorems/c804b252-25fe-5470-9fa0-fa95a5c9f1d4
-- title:
--   Noise-mass terms of Lemma 4.3 sum to at most $n\eta/(\lambda k)$
-- statement:
--   Let $\lambda>0$, $k>0$, $\eta\in\mathbb R$ and $L\in\mathbb N$. For each layer $\ell$ let $\tau_\ell:\{0,1\}^\ell\to[0,\infty)$ satisfy $\sum_{s\in\{0,1\}^\ell}\tau_\ell(s)\le\eta$, and let $S_\ell\subseteq\{0,1\}^\ell$ be any set of selected prefixes. Then
--
--   $$\sum_{\ell=0}^{L-1}\ \sum_{s\in S_\ell}\frac{\tau_\ell(s)}{\lambda k}\ \le\ \frac{L\,\eta}{\lambda k}.$$
--
--   In the proof of Lemma 4.3, $\tau_\ell(s)=\mathrm{tr}(|s\rangle\langle s|\otimes I\,\nu)$ is the noise mass of prefix $s$, whose sum over a layer is $\mathrm{tr}(\nu)=1-\lambda\le\eta$, and $S_\ell$ is the set of high-mass prefixes ($\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)\ge p/2^\ell$). The lemma bounds the accumulated noise-energy term from Lemma 4.2 by $n\eta/(\lambda k)$, which is $O(\varepsilon)$ by the choice $k=\lceil n\eta/(\Delta\varepsilon)\rceil$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (pp. 16–17): the terms $c\sum_{\ell}\sum_{s:\,\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)\ge p/2^\ell}\frac{\mathrm{tr}(|s\rangle\langle s|\otimes I\nu)}{\lambda k}$ are bounded by $\frac{n\eta}{\lambda k}$ in "$\le ce^{cn/k}\Big(\frac{np}{\lambda}+\frac{n\eta}{\lambda k}+\dots\Big)$", using $\sum_s\mathrm{tr}(|s\rangle\langle s|\otimes I\nu)=\mathrm{tr}(\nu)=1-\lambda\le\eta$.

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem noise_mass_layer_sum :
    ∀ (lam k η : ℝ) (L : ℕ), 0 < lam → 0 < k → ∀ (τ : (ℓ : ℕ) → (Fin ℓ → ZMod 2) → ℝ) (sel : (ℓ : ℕ) → Finset (Fin ℓ → ZMod 2)), (∀ ℓ s, 0 ≤ τ ℓ s) → (∀ ℓ, ∑ s, τ ℓ s ≤ η) → ∑ ℓ ∈ Finset.range L, ∑ s ∈ sel ℓ, τ ℓ s / (lam * k) ≤ L * η / (lam * k) := by sorry

end QuantumOnePCA369.PauliPCA
