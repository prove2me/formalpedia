-- Prove2me | Theorems.hex_8a.hex_dd.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_small_t_chain
-- name    : QuantumOnePCA369.PauliPCA.davis_kahan_small_t_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:41:44.657066+00:00
-- url     : https://prove2.me/theorems/8adde141-316b-58cd-b212-548e6418b267
-- title:
--   Small-$t$ branch of Lemma 4.2: $s^2\le\frac{80\tau}{\lambda k}+\frac{160ke^2}{\lambda(\lambda V+t)}$
-- statement:
--   Let $\lambda>0$, $V>0$ (the squared norm $\langle v|v\rangle$), $0\le\tau\le t$ (with $\tau=\mathrm{tr}(\nu)$), $t<\lambda V/2$, $k\ge1$ and $e\ge0$ (with $e=\|\xi\|_\infty$). Put
--   $$A=\frac{\tau^2}{k}+2\tau e,\qquad X=\sqrt A+2e .$$
--   Suppose $s\ge0$ (the norm $\|(I-\Pi)v\|_2$) and $c\ge\frac14(\lambda V+t)$ (the coefficient $\lambda V-\tau/k$) satisfy inequality (4) of Lemma 4.2,
--   $$c\,s\le X\sqrt V .$$
--   Then
--   $$s^2\ \le\ \frac{16V}{(\lambda V+t)^2}X^2\ \le\ \frac{32}{\lambda(\lambda V+t)}\Big(A+4e^2\Big)\ \le\ \frac{160}{\lambda(\lambda V+t)}\Big(\frac{\tau^2}{k}+ke^2\Big)\ \le\ \frac{80\,\tau}{\lambda k}+\frac{160\,k e^2}{\lambda(\lambda V+t)} .$$
--
--   This is the computation concluding the small-$t$ branch of Lemma 4.2, a Davis–Kahan-type bound for the residual of a non-unit spike $|v\rangle$ outside the top-$k$ eigenspace of the noisy matrix $\hat\sigma=\sigma+\xi$. Together with the large-$t$ branch it gives $\|(I-\Pi)v\|^2\lesssim\frac{t}{\lambda k}+\frac{k\|\xi\|^2_\infty}{\lambda(\lambda V+t)}$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14), small-$t$ branch: "By (4), we have $\|(I-\Pi)|v\rangle\|_2^2\le\frac{16\langle v|v\rangle}{(\lambda\langle v|v\rangle+t)^2}\Big(\big(\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty\big)^{1/2}+2\|\xi\|_\infty\Big)^2\le\frac{32}{\lambda(\lambda\langle v|v\rangle+t)}\big(\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty+4\|\xi\|^2_\infty\big)\le\frac{160}{\lambda(\lambda\langle v|v\rangle+t)}\big(\frac{\mathrm{tr}(\nu)^2}{k}+k\|\xi\|_\infty^2\big)\le\frac{80\,\mathrm{tr}(\nu)}{\lambda k}+\frac{160k\|\xi\|^2_\infty}{\lambda(\lambda\langle v|v\rangle+t)}$. In the third line we used Young's inequality. In the fourth, that $\mathrm{tr}(\nu)\le t$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem davis_kahan_small_t_chain :
    ∀ (lam V τ t k e s c : ℝ), 0 < lam → 0 < V → 0 ≤ τ → τ ≤ t → t < lam * V / 2 → 1 ≤ k → 0 ≤ e → 0 ≤ s → (lam * V + t) / 4 ≤ c → c * s ≤ (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) * Real.sqrt V → s ^ 2 ≤ 16 * V / (lam * V + t) ^ 2 * (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) ^ 2 ∧ 16 * V / (lam * V + t) ^ 2 * (Real.sqrt (τ ^ 2 / k + 2 * τ * e) + 2 * e) ^ 2 ≤ 32 / (lam * (lam * V + t)) * (τ ^ 2 / k + 2 * τ * e + 4 * e ^ 2) ∧ 32 / (lam * (lam * V + t)) * (τ ^ 2 / k + 2 * τ * e + 4 * e ^ 2) ≤ 160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) ∧ 160 / (lam * (lam * V + t)) * (τ ^ 2 / k + k * e ^ 2) ≤ 80 * τ / (lam * k) + 160 * k * e ^ 2 / (lam * (lam * V + t)) := by sorry

end QuantumOnePCA369.PauliPCA
