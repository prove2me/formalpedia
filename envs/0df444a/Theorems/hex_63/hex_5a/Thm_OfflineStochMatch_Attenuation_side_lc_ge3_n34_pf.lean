-- Prove2me | Theorems.hex_63.hex_5a.Thm_OfflineStochMatch_Attenuation_side_lc_ge3_n34_pf
-- name    : OfflineStochMatch.Attenuation.side_lc_ge3_n34_pf
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:44:17.167413+00:00
-- url     : https://prove2.me/theorems/635a50dd-ae9c-573a-a154-43d82e8576a3
-- title:
--   Patience $3,4$ local inequality: product-free form
-- statement:
--   This is a product-free strengthening of the patience-$n$ local inequality `side_lc_ge3` for $n\in\{3,4\}$: the subset sums over the other edges are replaced by explicit exponentials of per-edge quantities.
--
--   Let $n\in\{3,4\}$ and $D$ a finite set of edges; for every $f\in D$ let $p_f\in[0,1]$ and $0\le a_f\le e^{-p_f/2}$. Put $r_f=1-p_f$, $q_f=1-p_fa_f/2$,
--
--   $$\kappa_f=\frac{a_f}{q_f},\qquad \dot\kappa_f=\frac{a_f(1-a_f)}{q_f^2},$$
--
--   $K=\sum_f\kappa_f$, $R=\sum_fr_f\kappa_f$, $c=\min\{1,(n-1)/R\}$ and $\Theta=cR$, and assume the budget $\sum_fp_f\kappa_f+(1-c)R\le1$. Write $e_m(x)=\sum_{i<m}x^i/i!$ and
--
--   $$\Psi_n=\int_0^1e^{-vK}e_n(v\Theta)\,dv,\quad \Psi_n^{(1)}=\int_0^1v\,e^{-vK}e_n(v\Theta)\,dv,\quad \Phi^{(1)}=\int_0^1v\,e^{-vK}e_{n-1}(v\Theta)\,dv.$$
--
--   Let
--
--   $$\lambda(x)=x+\frac{x^2}{2}+\frac{x^3}{3(1-x)}\qquad(0\le x<1),$$
--
--   an upper bound for $-\log(1-x)$. For $f\in D$ and $v\in[0,1]$ put, over the other edges $g\in D\setminus\{f\}$,
--
--   $$\Lambda_f(v)=\sum_{g\ne f}\lambda(va_g),\qquad w_g(v)=v\,r_ga_g\,e^{\lambda(va_g)},\qquad s_1=\sum_{g\ne f}w_g,\quad s_2=\sum_{g\ne f}w_g^2,$$
--
--   and $T_f(v)=1+s_1$ if $n=3$, $T_f(v)=1+s_1+(s_1^2-s_2)/2$ if $n=4$. Then
--
--   $$
--   \begin{aligned}
--   0\le{}&1-\Big(1+\sum_fa_f\Big)\Psi_n+\Big(\sum_f\dot\kappa_f\Big)\Psi_n^{(1)}-c\Big(\sum_fr_f\dot\kappa_f\Big)\Phi^{(1)}\\
--   &+\sum_{f\in D}r_fa_f\int_0^1e^{-\Lambda_f(v)}\,T_f(v)\,dv.
--   \end{aligned}
--   $$
--
--   **Role.** Since $1-va_g\ge e^{-\lambda(va_g)}$, every subset term of the probability $V_{n-1}(D\setminus\{f\};v)$ is at least $e^{-\Lambda_f(v)}\prod_{g\in F}w_g$, and $T_f$ is the truncated elementary symmetric sum $e_0+e_1$ (resp. $e_0+e_1+e_2$) of the weights $w_g$. So this statement implies the cases $n=3,4$ of `side_lc_ge3`. The other edges now enter only through sums of per-edge quantities, which makes the inequality amenable to a per-edge certificate. Numerically it holds in all tested configurations, including adversarial ones with many tiny edges and one or two large edges; the smallest normalised margin found is about $0.019\sum a_f^2$ for $n=3$ and $0.0066\sum a_f^2$ for $n=4$.
--
--   **Formalization Note** $R$, $c$, $K$ and $\Theta$ are passed as variables together with their defining equations. In Lean the division $x^3/(3(1-x))$ is total, so at the single point $va_g=1$ (possible only when $v=1$, $a_g=1$) the integrand takes an irrelevant finite value.
-- source:
--   Own derivation; Lemma 4 is Baveja et al. as stated in Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 3.2, Lemma 4, p. 12; part of the sub-solution argument completing the bound (9) there, pp. 11-15

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_ge3_n34_pf {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (n : ℕ)
    (hn : 3 ≤ n) (hn4 : n ≤ 4) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ (n : ℝ) - 1 then 1 else ((n : ℝ) - 1) / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1) :
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            Real.exp (-∑ g ∈ D.erase f, (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) *
              (1 + ∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))
                + (if n = 4 then ((∑ g ∈ D.erase f, v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2
                    - ∑ g ∈ D.erase f, (v * (1 - p g) * a g * Real.exp (v * a g + (v * a g) ^ 2 / 2 + (v * a g) ^ 3 / (3 * (1 - v * a g)))) ^ 2) / 2 else 0)) := by sorry

end OfflineStochMatch.Attenuation
