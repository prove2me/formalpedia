-- Prove2me | Theorems.hex_99.hex_40.Thm_FoundationsML_MultiClass_decoupled_probability_models_power_log_logit
-- name    : FoundationsML.MultiClass.decoupled_probability_models_power_log_logit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:08:46.277983+00:00
-- url     : https://prove2.me/theorems/99400665-ec35-5266-8037-1771b5af44b1
-- title:
--   Decoupled probability models: power model $q=(f^*)^{1-\alpha}$ (paper prints $1/(1-\alpha)$), $q=f^*$, $q=\sigma(f^*)$ (Zhang §4.4.2)
-- statement:
--   This verifies three of the decoupled probability models listed by Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.4.2). It also corrects a typo in one of them.
--
--   **Setting.** In a decoupled formulation ($s(u)=u$ in Eq. (16)), the conditional risk $W(q,f)=\sum_c\big[q_c\psi(f_c)+t(f_c)\big]$ splits into one-dimensional problems. For each class probability $r=q_c$, the optimal score $f^\ast_c$ minimizes
--   $$
--   g_r(x)=r\,\psi(x)+t(x).
--   $$
--   The relation between $r$ and the minimizer is the method's *probability model*, Zhang's Eq. (18).
--
--   **Statement.**
--
--   1. (Power model, $\psi(u)=-u^\alpha/\alpha$ with $0<\alpha<1$, $t(u)=u$.) For $r>0$, the function $x\mapsto-r\,x^\alpha/\alpha+x$ on $[0,\infty)$ has the unique minimizer $x^\ast=r^{1/(1-\alpha)}$. Hence the probability model is
--   $$r=(x^\ast)^{1-\alpha}.$$
--   2. (Correction.) The relation printed in the paper, $q_c=(f^\ast_c)^{1/(1-\alpha)}$, is false in general. For example, with $\alpha=\tfrac12$ and $r=\tfrac14$ the minimizer is $x^\ast=\tfrac1{16}$, while $(x^\ast)^{2}=\tfrac1{256}\ne\tfrac14$.
--   3. (Log model, $\psi(u)=-\ln u$, $t(u)=u$.) For $r>0$, the function $x\mapsto-r\ln x+x$ on $(0,\infty)$ is minimized at $x^\ast=r$, i.e. $q_c=f^\ast_c$.
--   4. (Binary-logistic model, $\psi(u)=-u$, $t(u)=\ln(1+e^u)$.) For $0<r<1$, the function $x\mapsto-rx+\ln(1+e^x)$ is minimized at $x^\ast=\ln\frac r{1-r}$, and
--   $$r=\frac1{1+e^{-x^\ast}}.$$
--
--   The corrected power model also changes the normalization Zhang suggests. The constraint that makes the estimated probabilities sum to one is $\sum_k(f_k)^{1-\alpha}=1$, not $\sum_k(f_k)^{1/(1-\alpha)}=1$.
--
--   **Formalization Note.** Real powers are `Real.rpow`. Item 2 is stated as the negation of the universally quantified printed identity.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.4.2, Eq. (18) and the listed models phi(u)=-ln u, phi(u)=-u^alpha/alpha (printed solution q_c=(f*_c)^{1/(1-alpha)} is a typo), phi(u)=-u with t(u)=ln(1+e^u)

import Mathlib

namespace FoundationsML.MultiClass

open Real

theorem decoupled_probability_models_power_log_logit :
    (∀ α r : ℝ, 0 < α → α < 1 → 0 < r →
      (∀ x : ℝ, 0 ≤ x → -r * (r ^ (1 / (1 - α))) ^ α / α + r ^ (1 / (1 - α)) ≤ -r * x ^ α / α + x) ∧
      (∀ x : ℝ, 0 ≤ x → x ≠ r ^ (1 / (1 - α)) →
        -r * (r ^ (1 / (1 - α))) ^ α / α + r ^ (1 / (1 - α)) < -r * x ^ α / α + x) ∧
      r = (r ^ (1 / (1 - α))) ^ (1 - α)) ∧
    ¬ (∀ α r : ℝ, 0 < α → α < 1 → 0 < r → r = (r ^ (1 / (1 - α))) ^ (1 / (1 - α))) ∧
    (∀ r : ℝ, 0 < r → ∀ x : ℝ, 0 < x → -r * Real.log r + r ≤ -r * Real.log x + x) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      (∀ x : ℝ, -r * Real.log (r / (1 - r)) + Real.log (1 + Real.exp (Real.log (r / (1 - r)))) ≤
        -r * x + Real.log (1 + Real.exp x)) ∧
      r = 1 / (1 + Real.exp (-Real.log (r / (1 - r))))) := by sorry

end FoundationsML.MultiClass
