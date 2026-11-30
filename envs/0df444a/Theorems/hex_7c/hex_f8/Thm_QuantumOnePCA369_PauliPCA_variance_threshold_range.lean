-- Prove2me | Theorems.hex_7c.hex_f8.Thm_QuantumOnePCA369_PauliPCA_variance_threshold_range
-- name    : QuantumOnePCA369.PauliPCA.variance_threshold_range
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:07.717964+00:00
-- url     : https://prove2.me/theorems/7cf87611-8083-5166-91df-f3f7d50d11fb
-- title:
--   $\beta^2_{\min}\le\beta^2_s\le\beta^2_{\max}$ for blocks of mass $\ge p_\ell$ (proof of Lemma 3.7)
-- statement:
--   Let $k\ge0$, $\ell\in\mathbb N$ and $0\le p\le t\le1$. Then
--
--   $$3k\Bigl(p^2+\frac p{2^\ell}\Bigr)\ \le\ 3k\Bigl(t^2+\frac t{2^\ell}\Bigr)\ \le\ 24k .$$
--
--   In the proof of Lemma 3.7, $t=\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)\le1$ is the mass of the block $s$ and $p=p_\ell$ the mass threshold. The inequality says that the variance proxy $\beta_s^2=3k(t^2+t/2^\ell)$ of every block of mass at least $p_\ell$ lies in the window $[\beta^2_{\min},\beta^2_{\max}]$ of Algorithm 3. This is the hypothesis under which Lepskii's method (Lemma 3.2) applies.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.7 (p. 11): "For $s\in\{0,1\}^\ell$, let $\beta_s^2=3k\bigl(\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)^2+\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)/2^\ell\bigr)$. If $\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)\ge p_\ell$, then $\beta^2_{\min}\le\beta^2_s\le\beta^2_{\max}$." Algorithm 3, line 1: $\beta^2_{\min}=3k(p_\ell^2+p_\ell/2^\ell)$, $\beta^2_{\max}=24k$.

import Mathlib

open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem variance_threshold_range :
    ∀ (k p t : ℝ) (ℓ : ℕ), 0 ≤ k → 0 ≤ p → p ≤ t → t ≤ 1 → 3 * k * (p ^ 2 + p / 2 ^ ℓ) ≤ 3 * k * (t ^ 2 + t / 2 ^ ℓ) ∧ 3 * k * (t ^ 2 + t / 2 ^ ℓ) ≤ 24 * k := by sorry

end QuantumOnePCA369.PauliPCA
