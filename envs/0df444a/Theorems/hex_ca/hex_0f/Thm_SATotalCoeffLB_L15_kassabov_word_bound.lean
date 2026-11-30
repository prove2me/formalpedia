-- Prove2me | Theorems.hex_ca.hex_0f.Thm_SATotalCoeffLB_L15_kassabov_word_bound
-- name    : SATotalCoeffLB.L15.kassabov_word_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:06:35.146716+00:00
-- url     : https://prove2.me/theorems/ca0f3383-43ef-58d1-ab4f-99431a72c83f
-- title:
--   Uniform two-sided spectral bound for words in Kassabov's generators of $\mathrm{SL}(3s;\mathbb F_2)$
-- statement:
--   Let $G_s=\mathrm{SL}(3s;\mathbb F_2)$ with Kassabov's fourteen generators $\sigma_0,\dots,\sigma_{13}$ (the family $\Sigma_{3s}$). For a word $w=(w_0,\dots,w_{k-1})\in\{0,\dots,13\}^k$ write $\sigma_w=\sigma_{w_0}\sigma_{w_1}\cdots\sigma_{w_{k-1}}$.
--
--   There is a constant $\gamma\in(0,1)$, independent of $s$, such that for all $s\ge1$, all $k\ge0$ and all real functions $u,v$ on $G_s$ with $\sum_g u(g)=\sum_g v(g)=0$,
--
--   $$\Big|\sum_{g\in G_s}\sum_{w\in\{0,\dots,13\}^k} u(g)\,v(\sigma_w g)\Big|\le 14^k(1-\gamma)^k\,\|u\|_2\,\|v\|_2,$$
--
--   and the same bound holds with $v(g\,\sigma_w)$ in place of $v(\sigma_w g)$.
--
--   Equivalently, the left and right random walks on $G_s$ driven by $k$ steps of the uniform distribution on $\Sigma_{3s}$ contract the space of mean-zero functions by the factor $(1-\gamma)^k$ in operator norm. This is the two-sided expansion of the Cayley graphs $\mathrm{Cay}(G_s,\Sigma_{3s}^{\,k})$ (as multisets) needed to build left-right Cayley complexes, and it follows from Kassabov's uniform Kazhdan constant together with the lower bound $\lambda_{\min}\ge-1+1/63$.
-- source:
--   Anshu–Balasubramanian–Haferkamp–Harrow–Tan, Depth-1 expanders on the unitary group and applications, arXiv:2609.01605, Theorem 2.11, Lemma 2.4(a), Lemma 2.12 (Kassabov's uniform expansion of SL(3s;F_2)); used as the expander ingredient for Lemma 15 of Chen–Jin (via the DELLM left-right Cayley complex).

import Mathlib
import Definitions.hex_72.hex_6d.Def_DepthOneQExp_sigma

namespace SATotalCoeffLB.L15

theorem kassabov_word_bound :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ s : ℕ, 1 ≤ s → ∀ k : ℕ,
      ∀ u v : Matrix.SpecialLinearGroup (Fin (3 * s)) (ZMod 2) → ℝ,
        ∑ g, u g = 0 → ∑ g, v g = 0 →
        |∑ g, ∑ w : Fin k → Fin 14,
            u g * v ((List.ofFn fun i => DepthOneQExp.sigma s (w i)).prod * g)| ≤
          (14 : ℝ) ^ k * (1 - γ) ^ k * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) ∧
        |∑ g, ∑ w : Fin k → Fin 14,
            u g * v (g * (List.ofFn fun i => DepthOneQExp.sigma s (w i)).prod)| ≤
          (14 : ℝ) ^ k * (1 - γ) ^ k * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2) := by sorry

end SATotalCoeffLB.L15
