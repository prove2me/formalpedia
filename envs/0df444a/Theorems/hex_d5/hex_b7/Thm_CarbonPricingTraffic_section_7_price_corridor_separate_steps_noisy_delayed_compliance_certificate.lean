-- Prove2me | Theorems.hex_d5.hex_b7.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_noisy_delayed_compliance_certificate
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_noisy_delayed_compliance_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:18:02.399214+00:00
-- url     : https://prove2.me/theorems/d5b7253a-e544-5d6f-a105-5cdbc274e964
-- title:
--   Delayed corridor-pricing compliance certificate below the ceiling
-- statement:
--   **An explicit compliance certificate for noisy corridor pricing with delayed measurements.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and $B_j$ are the targets used by the pricing rule, while $\bar B_j$ denote the true caps to be respected. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Each price is confined to a corridor $[\ell_j,h_j]$ with $0\le\ell_j$. Let $\lambda^*$ be a corridor equilibrium with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator learns emissions with a delay of $d\ge0$ periods and with measurement noise: in period $k$ it observes $o^k$, a noisy measurement of the emissions $G(x(\lambda^{k-d}))$ of $d$ periods earlier. Starting from $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(o^k_j-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 ,$$
--   with the convention $\lambda^{i}=\lambda^0$ for $i<0$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the weighted measurement noise is bounded: $\bigl(\sum_jw_j(o^k_j-G_j(x(\lambda^{k-d})))^2\bigr)^{1/2}\le V$ for all $k$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$, $\beta=\alpha C_w/\mu$ and $L_j=\|g_j\|\sqrt{C_w}/\mu$, and assume $q+2\beta<1$. Let $\rho\in(0,1]$ satisfy $(q+\beta)\rho^d+\beta\le\rho^{d+1}$, and let $R_0\ge\|\lambda^0-\lambda^*\|_w$. Then for every period $n$ and every pollutant $j$ with $\lambda^*_j<h_j$,
--   $$L_j\Bigl(\rho^nR_0+\frac{\alpha V}{1-q-2\beta}\Bigr)\le\bar B_j-B_j\quad\Longrightarrow\quad G_j(x(\lambda^n))\le\bar B_j .$$
--
--   Every quantity in the certificate is known in advance, so a regulator facing both reporting delays and measurement noise can compute, before starting, a period after which the true caps are guaranteed, provided the targets leave a margin larger than $L_j\alpha V/(1-q-2\beta)$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The delayed index is the natural-number subtraction `k - d`, so for $k\le d$ the observation $o^k$ measures the emissions at $\lambda^0$. The quantities $q$ and $\beta$ are passed as parameters together with their defining equations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy weighted corridor pricing with a d-period measurement delay (noise ≤ V), run against targets B_j, with q = √(1 − α κ), β = α C_w / μ, q + 2β < 1, L_j = ‖g_j‖ √C_w / μ, an admissible rate ρ ∈ (0, 1] with (q + β) ρ^d + β ≤ ρ^(d+1), and a bound ‖λ_0 − λ*‖_w ≤ R₀: for every n and every j with λ*_j < hi_j, if L_j (ρ^n R₀ + α V / (1 − q − 2β)) ≤ B̄_j − B_j then G_j(x(λ_n)) ≤ B̄_j. -/
theorem section_7_price_corridor_separate_steps_noisy_delayed_compliance_certificate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (d : ℕ) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k, Real.sqrt (∑ j, w j *
      (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam (k - d)))) ^ 2) ≤ V)
    (q β : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) (hlt : q + 2 * β < 1)
    (Bcap : J → ℝ) (R0 : ℝ) (hR0 : Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) ≤ R0)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1)) :
    ∀ n j, ls j < hi j → Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ * (ρ ^ n * R0 + α * V / (1 - q - 2 * β)) ≤ Bcap j - B j →
      Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ Bcap j := by sorry

end CarbonPricingTraffic
