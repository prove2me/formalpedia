-- Prove2me | Theorems.hex_b9.hex_ac.Thm_QuantumOnePCA369_PauliPCA_lepskii_range_log_bound
-- name    : QuantumOnePCA369.PauliPCA.lepskii_range_log_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:44:56.601062+00:00
-- url     : https://prove2.me/theorems/b9ac7e1b-5ea3-5484-9dda-a198eebb039b
-- title:
--   Lemma 3.7: $\beta^2_{\max}/\beta^2_{\min}\le8\cdot2^\ell/p^2$ and $\log(\cdot)\le6(\ell+1)\log(k/p\delta)$
-- statement:
--   Let $k\ge1$, $0<p\le\tfrac12$, $0<\delta\le1$ and $\ell\in\mathbb N$. With the variance thresholds $\beta^2_{\min}=3k\big(p^2+p/2^\ell\big)$ and $\beta^2_{\max}=24k$ of Algorithm 3,
--
--   1. $\displaystyle\frac{\beta^2_{\max}}{\beta^2_{\min}}=\frac{24k}{3k(p^2+p/2^\ell)}\le\frac{8\cdot2^\ell}{p^2}$;
--   2. $\displaystyle\log\Big(\frac{8\cdot2^\ell}{p^2}\cdot\frac{2k\cdot2^\ell}{\delta}\Big)\le6(\ell+1)\log\frac{k}{p\delta}$.
--
--   These are the two estimates used in the second line of the proof of Lemma 3.7. They convert the logarithmic factor from Lepskii's method (Lemma 3.2), taken over the $2k\cdot2^\ell$ events of a layer, into the form $(\ell+1)\log(k/p_\ell\delta)$ that appears in the layer error bound. Item 2 makes the implicit constant explicit (it equals $6$).
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.7 (pp. 11–12): "$\|\hat\rho_s-(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|^2_\infty\lesssim\frac{\beta_s^2}{M}\log\Big(\frac{\beta^2_{\max}}{\beta^2_{\min}}\cdot\frac{2k\cdot2^\ell}{\delta}\Big)\lesssim\frac{k(\ell+1)\log(k/p_\ell\delta)}{M}\big(\dots\big)$. In the second line we used $p_\ell\le1/2$ and $\frac{\beta^2_{\max}}{\beta^2_{\min}}\le\frac{8}{p^2_\ell+p_\ell/2^\ell}\le\frac{8\cdot2^\ell}{p^2_\ell}$." Here $\beta^2_{\min}=3k(p_\ell^2+p_\ell/2^\ell)$ and $\beta^2_{\max}=24k$ (Algorithm 3).

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_range_log_bound :
    ∀ (k p δ : ℝ) (ℓ : ℕ), 1 ≤ k → 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 → 24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)) ≤ 8 * 2 ^ ℓ / p ^ 2 ∧ Real.log (8 * 2 ^ ℓ / p ^ 2 * (2 * k * 2 ^ ℓ) / δ) ≤ 6 * ((ℓ : ℝ) + 1) * Real.log (k / (p * δ)) := by sorry

end QuantumOnePCA369.PauliPCA
