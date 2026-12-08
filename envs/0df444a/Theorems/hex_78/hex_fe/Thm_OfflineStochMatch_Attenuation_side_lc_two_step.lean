-- Prove2me | Theorems.hex_78.hex_fe.Thm_OfflineStochMatch_Attenuation_side_lc_two_step
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T16:12:37.551027+00:00
-- url     : https://prove2.me/theorems/78fe0ee5-e981-5e8d-a945-77960105c623
-- title:
--   Patience-two Poissonization step lemma (largest edge into the cloud)
-- statement:
--   This is the **Poissonization step lemma** for the patience-two core inequality `side_lc_two_core`. Together with an induction that replaces the edges one at a time, largest first, it implies that inequality.
--
--   **Setting.** A *mixed configuration* consists of a finite set $D$ of edges and a Poisson "cloud" of infinitesimal edges with total $\kappa$-mass $K_c$ and total $r$-mass $R_c$, where $0\le R_c\le K_c$. Each edge $g\in D$ has $p_g\in[0,1]$ and $0\le a_g\le e^{-p_g/2}$. Put $r_g=1-p_g$, $q_g=1-p_ga_g/2$,
--   $$\kappa_g=\frac{a_g}{q_g},\qquad \dot\kappa_g=\frac{a_g(1-a_g)}{q_g^2}.$$
--   The totals are
--   $$K=\sum_{g\in D}\kappa_g+K_c,\qquad R=\sum_{g\in D}r_g\kappa_g+R_c,$$
--   with $c=\min\{1,1/R\}$ and $\Theta=cR$. Assume the budget condition $\sum_{g\in D}p_g\kappa_g+(K_c-R_c)+(1-c)R\le 1$ and $R\le 3/2$.
--
--   Fix an edge $f\in D$ of **maximal** $a_f$. For $v\in[0,1]$ put
--   $$\beta_f(v)=1-va_f-e^{-v\kappa_f},\qquad Q(v)=\prod_{g\in D\setminus f}(1-va_g),\qquad S(v)=\sum_{g\in D\setminus f} r_ga_g\prod_{h\in D\setminus\{f,g\}}(1-va_h),$$
--   and write $J_k=\int_0^1 v^ke^{-vK}\,dv$. Then
--   $$
--   \begin{aligned}
--   0\le{}&\int_0^1 e^{-vK_c}\Big[Q(v)\big(r_f(a_f-\kappa_fe^{-v\kappa_f})+R_c\,\beta_f(v)\big)+S(v)\,\beta_f(v)\Big]dv\\
--   &+(\kappa_f-a_f)(J_0+\Theta J_1)-(\kappa_f-\dot\kappa_f)\big(J_1+\Theta J_2-c\,r_fJ_1\big)+(1-c)\,r_f\kappa_f\,J_0 .
--   \end{aligned}
--   $$
--
--   **Role.** Write $\mathcal M(D;K_c,R_c)$ for the left-hand side of the core inequality evaluated on the mixed configuration (the cloud contributes the factor $e^{-vK_c}$ and the term $R_c\int_0^1\prod_D(1-va)e^{-vK_c}$). The first two lines above are exactly
--   $$\mathcal M(D;K_c,R_c)-\mathcal M\big(D\setminus f;\,K_c+\kappa_f,\,R_c+r_f\kappa_f\big),$$
--   the change caused by dissolving edge $f$ into the cloud. This change keeps $K$, $R$ and the budget fixed. Since $\mathcal M(\emptyset;K,R)=(1-c)RJ_0$, summing the lemma over the steps gives $\mathcal M(D;0,0)\ge 0$, which is the core inequality. The term $(1-c)r_f\kappa_fJ_0$ is the share of the base value assigned to edge $f$, so the induction works for every $R$.
--
--   **Numerical evidence.** Adversarial optimisation over up to three groups of identical rest edges plus a cloud gives a minimum of the right-hand side divided by $a_f^2$ of about $0.0031$ for $R\le 3/2$, attained at two edges with equal $a=0.576$ and $R=1$. Near the Poisson limit $K=R=1$ the minimum is about $0.0043$.
--
--   **Formalization Note.** $D\setminus f$ is `D.erase f` and $D\setminus\{f,g\}$ is `(D.erase f).erase g`. Maximality of $a_f$ is the hypothesis `hmax`. The corrections use the same integral forms as `side_lc_two_core`.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); step lemma of a Poissonization induction proving side_lc_two_core in this mission's decomposition

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R c K Θ : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hΘ : Θ = c * R)
    (hbud : ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2) :
    0 ≤ (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2)))))))
      + ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p f) * (a f / (1 - p f * a f / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by sorry

end OfflineStochMatch.Attenuation
