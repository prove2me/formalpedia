-- Prove2me | Theorems.hex_ca.hex_53.Thm_CarbonPricingTraffic_section_7_single_pollutant_explicit_linear_rate
-- name    : CarbonPricingTraffic.section_7_single_pollutant_explicit_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:41:50.177757+00:00
-- url     : https://prove2.me/theorems/ca53663d-085f-5ead-ad1d-41a3f1a0c88b
-- title:
--   Fully explicit linear convergence of single-pollutant trial-and-error pricing: κ = μS/L_τ²
-- statement:
--   **Fully explicit linear convergence of single-pollutant trial-and-error pricing.**
--
--   Consider a traffic network with commodities $i$, path sets $P_i$, and a latency map $\tau$ that is, on the feasible flows, $\mu$-strongly monotone ($\mu>0$) and $L_\tau$-Lipschitz ($L_\tau>0$). There is a single pollutant with constant emission factors $g_{i,p}$, total $G(x)=\sum_{i,p}g_{i,p}x_{i,p}$ and cap $B$. Let $\bar g_i$ be the mean emission factor of the paths of commodity $i$ and
--   $$S=\sum_i\sum_{p\in P_i}\bigl(g_{i,p}-\bar g_i\bigr)^2$$
--   the within-commodity spread. Assume:
--
--   1. the Wardrop equilibrium $x(\lambda)$ at every price $\lambda\ge0$ uses every path, and so does $x^*$;
--   2. $(\lambda^*,x^*)$ is an equilibrium price: $\lambda^*\ge0$, $G(x^*)\le B$ and $\lambda^*(B-G(x^*))=0$.
--
--   Set $\kappa=\mu S/L_\tau^2$ and choose $\alpha>0$ with $\alpha\kappa\le1$ and $\alpha\|g\|^4\le\kappa\mu^2$. Run the trial-and-error update
--   $$\lambda^{k+1}=\max\bigl\{0,\;\lambda^k+\alpha\bigl(G(x(\lambda^k))-B\bigr)\bigr\}$$
--   from $\lambda^0\ge0$. Then for every $n$,
--   $$(\lambda^n-\lambda^*)^2\le\Bigl(1-\frac{\alpha\mu S}{L_\tau^2}\Bigr)^n(\lambda^0-\lambda^*)^2 .$$
--
--   The convergence factor is explicit in the network data: the monotonicity and Lipschitz constants of the latencies and the within-commodity spread of the emission factors. In particular, the price converges linearly as soon as some commodity has two paths with different emission factors.
--
--   **Formalization Note** The single pollutant is modelled by the index type `Unit`. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The step-size condition is stated as $\alpha\bigl(\sum_{i,p}g_{i,p}^2\bigr)^2\le\kappa\mu^2$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single pollutant, τ μ-strongly monotone and L_τ-Lipschitz, interior equilibria, S = Σ_{i,p}(g_{i,p} − ḡ_i)² the within-commodity spread: with κ = μS/L_τ², ακ ≤ 1 and α(Σ g²)² ≤ κμ², the trial-and-error update satisfies (λ_n − λ*)² ≤ (1 − ακ)ⁿ (λ_0 − λ*)². -/
theorem section_7_single_pollutant_explicit_linear_rate (N : Inst)
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 < Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : Unit → N.Path → ℝ)
    (B : Unit → ℝ)
    (xs : (Unit → ℝ) → N.Flow) (hxs : ∀ l : Unit → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (hxspos : ∀ l : Unit → ℝ, (∀ j, 0 ≤ l j) → ∀ ip, 0 < xs l ip)
    (ls : Unit → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls) (hxstarpos : ∀ ip, 0 < xstar ip)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hακ : α * (μ * (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) / Lτ ^ 2) ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ μ * (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) / Lτ ^ 2 * μ ^ 2)
    (lam : ℕ → Unit → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤
      (1 - α * (μ * (∑ ip : N.Path, (g () ip - (∑ p : N.P ip.1, g () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) / Lτ ^ 2)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 := by sorry

end CarbonPricingTraffic
