-- Prove2me | Theorems.hex_82.hex_ae.Thm_CarbonPricingTraffic_section_7_interior_separate_steps_linear_rate
-- name    : CarbonPricingTraffic.section_7_interior_separate_steps_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:35:56.636893+00:00
-- url     : https://prove2.me/theorems/82ae941c-956d-53f9-b4c4-c3a5de95afe2
-- title:
--   Linear convergence of weighted trial-and-error pricing from network data
-- statement:
--   **Linear convergence of trial-and-error pricing with separate steps from network data: interior equilibria and identifiable emission factors.**
--
--   Consider a traffic network with a latency map $\tau$ that is, on the feasible flows, $\mu$-strongly monotone ($\mu>0$) and $L_\tau$-Lipschitz ($L_\tau>0$), and $J$ pollutants with constant emission factors $g_j$, totals $G_j(x)=\sum_{i,p}g_{j,(i,p)}x_{i,p}$ and caps $B_j$. Assume:
--
--   1. **weighted identifiability:** for weights $w_j>0$ and some $\gamma\ge0$, $\gamma\|v\|_w\le\bigl\|\sum_jv_jg_j-\theta\bigr\|$, where $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$, for every $v\in\mathbb R^J$ and every vector $\theta$ that is constant on the paths of each commodity;
--   2. **interiority:** the Wardrop equilibrium $x(\lambda)$ at every nonnegative price vector $\lambda$ uses every path, and so does $x^*$;
--   3. $(\lambda^*,x^*)$ is an equilibrium price with $\lambda^*\ge0$, $G_j(x^*)\le B_j$ and complementary slackness $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Set $\kappa=\mu\gamma^2/L_\tau^2$ and choose $\alpha>0$ with $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$, where $C_w=\sum_jw_j\|g_j\|^2$. Run the trial-and-error update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\;\lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}$$
--   from $\lambda^0\ge0$. Then for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w^2\le\Bigl(1-\frac{\alpha\mu\gamma^2}{L_\tau^2}\Bigr)^n\|\lambda^0-\lambda^*\|_w^2 .$$
--
--   In contrast to the abstract linear-rate theorem, every constant here is computable from the network data: the monotonicity and Lipschitz constants of the latencies and the weighted identifiability constant of the emission factors.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Norms are Euclidean norms.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- If τ is μ-strongly monotone and L_τ-Lipschitz (L_τ > 0), the emission factors are γ-identifiable in the weighted norm and all relevant Wardrop equilibria are interior, then with κ = μγ²/L_τ², ακ ≤ 1 and αC_w² ≤ κμ², the weighted update λ_{k+1,j} = max(0, λ_{k,j} + α w_j(G_j(x(λ_k)) − B_j)) satisfies ‖λ_n − λ*‖_w² ≤ (1 − ακ)ⁿ ‖λ_0 − λ*‖_w². -/
theorem section_7_interior_separate_steps_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 < Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (γ : ℝ) (hγ : 0 ≤ γ)
    (hid : ∀ (v : J → ℝ) (θ : N.I → ℝ),
      γ * Real.sqrt (∑ j, v j ^ 2 / w j) ≤ Real.sqrt (∑ ip, (∑ j, v j * g j ip - θ ip.1) ^ 2))
    (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (hxspos : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → ∀ ip, 0 < xs l ip)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls) (hxstarpos : ∀ ip, 0 < xstar ip)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hακ : α * (μ * γ ^ 2 / Lτ ^ 2) ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ μ * γ ^ 2 / Lτ ^ 2 * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
      (1 - α * (μ * γ ^ 2 / Lτ ^ 2)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
