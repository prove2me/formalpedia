-- Prove2me | Theorems.hex_ba.hex_17.Thm_FoundationsML_MultiClass_binary_deep_boosting_complexity_term_asymptotics
-- name    : FoundationsML.MultiClass.binary_deep_boosting_complexity_term_asymptotics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:28:58.543135+00:00
-- url     : https://prove2.me/theorems/ba17f31c-18f9-5427-b3ab-5a2c30c02c1b
-- title:
--   Order of the confidence term $C(m,p)$ in the binary DeepBoost margin bound: $O\big(\sqrt{\tfrac{\log p}{\rho^2m}\log\tfrac{\rho^2m}{\log p}}\big)$
-- statement:
--   This theorem justifies the simplified form of the binary DeepBoost margin bound (Cortes, Mohri and Syed, *Deep Boosting*, ICML 2014, Theorem 1). It shows that the confidence terms of the bound are of the stated order.
--
--   **Setting.** Let $p\ge2$ be the number of base hypothesis families, $\rho>0$ the margin, and $\delta>0$ the confidence parameter. For a sample size $m$, Theorem 1 contains the confidence terms
--   $$
--   C(m,p)=\frac2\rho\sqrt{\frac{\log p}{m}}+\sqrt{\Big\lceil\frac4{\rho^2}\log\Big[\frac{\rho^2m}{\log p}\Big]\Big\rceil\frac{\log p}{m}+\frac{\log\frac2\delta}{2m}} .
--   $$
--
--   **Statement.** As $m\to\infty$,
--   $$
--   C(m,p)=O\left(\sqrt{\frac{\log p}{\rho^2m}\log\Big[\frac{\rho^2m}{\log p}\Big]}\right).
--   $$
--
--   Hence the bound of Theorem 1 reads $R(f)\le\widehat R_{S,\rho}(f)+\frac4\rho\sum_t\alpha_t\mathfrak R_m(H_{k_t})+C(m,p)$, where the last term vanishes at the rate above.
--
--   **Formalization Note.** The asymptotic statement is `IsBigO` along `atTop` for functions of $m\in\mathbb N$. The ceiling is the natural-number ceiling `⌈·⌉₊`, which agrees with the integer ceiling once the logarithm is positive, i.e. for all large $m$.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 2, Theorem 1 and the sentence after it: 'Thus, R(f) <= R_S,rho(f) + (4/rho) sum_t alpha_t R_m(H_kt) + C(m,p) with C(m,p) = O(sqrt(log p/(rho^2 m) log[rho^2 m/log p]))'

import Mathlib

namespace FoundationsML.MultiClass

open Filter Asymptotics in
theorem binary_deep_boosting_complexity_term_asymptotics (p : ℕ) (hp : 2 ≤ p) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    let C : ℕ → ℝ := fun m => 2 / ρ * Real.sqrt (Real.log p / m) +
      Real.sqrt (⌈4 / ρ ^ 2 * Real.log (ρ ^ 2 * m / Real.log p)⌉₊ * Real.log p / m +
        Real.log (2 / δ) / (2 * m))
    C =O[atTop] (fun m : ℕ =>
      Real.sqrt (Real.log p / (ρ ^ 2 * m) * Real.log (ρ ^ 2 * m / Real.log p))) := by sorry

end FoundationsML.MultiClass
