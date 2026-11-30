-- Prove2me | Theorems.hex_7f.hex_2f.Thm_FoundationsML_MultiClass_levy_rate_entropy_bound_and_scale_choice
-- name    : FoundationsML.MultiClass.levy_rate_entropy_bound_and_scale_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:28:35.554198+00:00
-- url     : https://prove2.me/theorems/7f2fc055-b5db-58cd-b074-3d4543ced596
-- title:
--   Entropy bound $\int_0^{\sqrt2}H^{1/2}(\delta u)du+\sqrt{\log(4M/\delta)}+1\le K\delta^{-\alpha/2}$, scale $\delta=n^{-1/(2+\alpha)}$ (Koltchinskii–Panchenko, Thm 9)
-- statement:
--   This theorem records the deterministic estimates in Koltchinskii and Panchenko's proof of the second statement of Theorem 9: the rate $n^{-1/(2+\alpha)}$ for the Lévy distance between empirical and true margin distributions under a polynomial entropy condition.
--
--   Let $0<\alpha<2$, $D>0$, $M>0$ and $0<\delta\le1$, and let $H:\mathbb R\to\mathbb R$ satisfy condition (4.2):
--   $$
--   H(u)\le Du^{-\alpha}\qquad(u>0).
--   $$
--   In the paper $H=H_{d_{P_n,2}}(\mathcal F;\cdot)$ is the random metric entropy. Then:
--
--   1. **(entropy and discretization terms)**
--   $$
--   \int_0^{\sqrt2}H^{1/2}(\delta u)\,du+\sqrt{\log\frac{4M}{\delta}}+1\le K\,\delta^{-\alpha/2},\qquad K=\frac{\sqrt D\,(\sqrt2)^{1-\alpha/2}}{1-\alpha/2}+\sqrt{|\log(4M)|+\frac1\alpha}+1;
--   $$
--   2. **(choice of $\delta$)** for every $n\ge1$, the scale $\delta_n=n^{-1/(2+\alpha)}$ satisfies $\delta_n\le1$ and
--   $$
--   \frac1{\sqrt n\,\delta_n^{\alpha/2}}=n^{-1/(2+\alpha)}=\delta_n .
--   $$
--
--   Part 1 is the step showing that the chaining bound
--   $$
--   \mathbb E_\varepsilon\hat R_n(\tilde{\mathcal G}_\delta)\le\frac c{\sqrt n}\Big[\int_0^{\sqrt2}H^{1/2}(\delta u)\,du+\sqrt{\log(4M/\delta)}+1\Big]
--   $$
--   is at most $c/(\sqrt n\,\delta^{\alpha/2})$. Part 2 shows that the choice $\delta=n^{-1/(2+\alpha)}$ balances the two terms in $\sup_f L(F_{n,f},F_f)\le\delta\vee c/(\sqrt n\,\delta^{\alpha/2})+t/\sqrt n$. This yields the rate $O(n^{-1/(2+\alpha)})$.
--
--   **Formalization Note** The integral is the Lean interval integral. No measurability of $H$ is assumed; a non-integrable integrand has Lean integral $0$, and the bound then holds trivially. The paper's constant $c$ is made explicit as $K$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, Theorem 9 condition (4.2) H(u) <= D u^{-alpha}, and proof of Theorem 9, p. 20: E_eps R_n(G_delta) <= c/sqrt(n) [int_0^{sqrt 2} H^{1/2}(F; delta u) du + sqrt(log(4M/delta)) + 1], 'which, under the condition (4.2), is bounded from above by c/(sqrt(n) delta^{alpha/2})'; 'Plugging in ... delta := c n^{-1/(2+alpha)}'

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem levy_rate_entropy_bound_and_scale_choice (α D M δ : ℝ) (hα0 : 0 < α) (hα2 : α < 2) (hD : 0 < D) (hM : 0 < M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (H : ℝ → ℝ) (hHD : ∀ u > 0, H u ≤ D * u ^ (-α)) :
    ((∫ u in (0 : ℝ)..Real.sqrt 2, Real.sqrt (H (δ * u))) + Real.sqrt (Real.log (4 * M / δ)) + 1 ≤
      (Real.sqrt D * Real.sqrt 2 ^ (1 - α / 2) / (1 - α / 2) +
        Real.sqrt (|Real.log (4 * M)| + 1 / α) + 1) * δ ^ (-α / 2)) ∧
    (∀ n : ℕ, 0 < n → (n : ℝ) ^ (-(1 / (2 + α))) ≤ 1 ∧
      1 / Real.sqrt n * ((n : ℝ) ^ (-(1 / (2 + α)))) ^ (-α / 2) = (n : ℝ) ^ (-(1 / (2 + α)))) := by sorry

end FoundationsML.MultiClass
