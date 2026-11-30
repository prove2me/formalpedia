-- Prove2me | Theorems.hex_9c.hex_1d.Thm_QuantumOnePCA369_PauliPCA_low_mass_residual_sum
-- name    : QuantumOnePCA369.PauliPCA.low_mass_residual_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:51:35.928137+00:00
-- url     : https://prove2.me/theorems/9c1d37e2-9090-5cd6-b9f4-d6e475de6906
-- title:
--   Low-mass prefixes contribute $\le p/\lambda$ per layer, $\le np/\lambda$ in total (Lemma 4.3)
-- statement:
--   Let $\lambda>0$ and $p\ge0$. For each layer $\ell\in\mathbb N$ let $t_\ell,r_\ell:\{0,1\}^\ell\to\mathbb R$ satisfy $r_\ell(s)\le t_\ell(s)/\lambda$ for all prefixes $s$. Then:
--
--   1. for every layer $\ell$,
--   $$\sum_{s\in\{0,1\}^\ell:\ t_\ell(s)<p/2^\ell}r_\ell(s)\le\frac p\lambda ;$$
--   2. for every $L\in\mathbb N$,
--   $$\sum_{\ell=0}^{L-1}\ \sum_{s:\ t_\ell(s)<p/2^\ell}r_\ell(s)\le\frac{Lp}{\lambda}.$$
--
--   In the proof of Lemma 4.3, $t_\ell(s)=\mathrm{tr}(|s\rangle\langle s|\otimes I\,\rho)$ is the mass of prefix $s$ and $r_\ell(s)=r_s$ is its residual, which satisfies $r_s\le\langle\psi_s|\psi_s\rangle\le t_\ell(s)/\lambda$. Prefixes below the mass threshold $p/2^\ell$ are not estimated by Algorithm 3, and this lemma shows that their total residual over all layers is at most $np/\lambda$. This is the first term in the final error bound, made $O(\varepsilon\Delta)$ by the choice $p=\varepsilon\Delta/n$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (pp. 16–17): the low-mass terms $\sum_{\ell}\sum_{s\in\{0,1\}^\ell,\ \mathrm{tr}(|s\rangle\langle s|\otimes I\rho)<p/2^\ell}r_s$ are bounded by $\frac{np}{\lambda}$ in "$\le ce^{cn/k}\Big(\frac{np}{\lambda}+\frac{n\eta}{\lambda k}+\dots\Big)$", where "we used $r_s\le\langle\psi_s|\psi_s\rangle\le\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)/\lambda$"; Algorithm 4 uses mass threshold $p/2^\ell$ at layer $\ell$ (line 10).

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem low_mass_residual_sum :
    ∀ (lam p : ℝ) (L : ℕ), 0 < lam → 0 ≤ p → ∀ (t r : (ℓ : ℕ) → (Fin ℓ → ZMod 2) → ℝ), (∀ ℓ s, r ℓ s ≤ t ℓ s / lam) → (∀ ℓ, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s ≤ p / lam) ∧ ∑ ℓ ∈ Finset.range L, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s ≤ L * p / lam := by sorry

end QuantumOnePCA369.PauliPCA
