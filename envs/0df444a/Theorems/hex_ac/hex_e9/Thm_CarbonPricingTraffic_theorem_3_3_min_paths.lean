-- Prove2me | Theorems.hex_ac.hex_e9.Thm_CarbonPricingTraffic_theorem_3_3_min_paths
-- name    : CarbonPricingTraffic.theorem_3_3_min_paths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:07.386585+00:00
-- url     : https://prove2.me/theorems/ace93184-fc9a-5f24-8b2b-8742b4c85981
-- title:
--   Theorem 3.3 (proof): only $\lambda^\top g$-minimal paths are used above $\alpha_0$
-- statement:
--   Fix a commodity $i$ and the separating price vector $\lambda$ from the proof of Theorem 3.3. Write $w_p=\lambda^\top g_{i,p}$ for its paths $p$ and $h^*_i=\min_pw_p$.
--
--   1. **Exclusion of expensive paths.** Let $q$ be a path with $w_q=h^*_i$. Let $p$ be a path with $w_p-w_q\ge m>0$, where $m$ is the denominator of $\alpha_0$ in (2), and suppose $\tau_{i,q}(x^*)-\tau_{i,p}(x^*)\le\Delta$ with $\Delta\ge0$ (the numerator of (2)). If $\alpha>\alpha_0=\Delta/m$, then
--   $$
--   \tau_{i,p}(x^*)+\alpha\,w_p\ \le\ \tau_{i,q}(x^*)+\alpha\,w_q
--   $$
--   is false. Hence in every Wardrop equilibrium $x^*$ for the cost $c^{\alpha\lambda}$, the path $p$ carries no flow.
--   2. **Minimality of $\lambda^\top G$.** If $x\ge0$ routes the demand $d$ ($\sum_px_p=d$) only on paths with $w_p=h^*$, where $h^*\le w_p$ for all $p$, then
--   $$
--   \sum_pw_px_p=d\,h^*\le\sum_pw_py_p
--   $$
--   for every $y\ge0$ with $\sum_py_p=d$.
--
--   Summed over the commodities, these two steps show that every equilibrium for the price $\alpha\lambda$ minimizes $x\mapsto\lambda^\top G(x)$ over the feasible flows. By the choice of $\lambda$ as a separating vector, its budget is therefore $B$, so $B$ is strictly implementable.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.3, pp. 12-13 (eq. (2) and the subsequent argument)

import Mathlib

namespace CarbonPricingTraffic

/-- **Path exclusion in the proof of Theorem 3.3** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 13).
1. Let `w_p = λᵀ g_{i,p}` and `h* = w_q = min_p w_p`. If a path `p` has `w_p - h* ≥ m > 0`,
   `τ_q - τ_p ≤ Δ` with `Δ ≥ 0`, and `α > α₀ = Δ / m`, then the equilibrium inequality
   `τ_p + α w_p ≤ τ_q + α w_q` fails; so `p` carries no flow in an equilibrium for `c^{α λ}`.
2. If `x ≥ 0` routes demand `d` only on paths with `w_p = h* = min w`, then
   `∑_p w_p x_p = d h* ≤ ∑_p w_p y_p` for every `y ≥ 0` routing demand `d`:
   `x` minimizes `λᵀ G` for this commodity. -/
theorem theorem_3_3_min_paths :
    (∀ τp τq wp wq α Δ m : ℝ, 0 < m → m ≤ wp - wq → τq - τp ≤ Δ → 0 ≤ Δ → Δ / m < α →
      ¬ (τp + α * wp ≤ τq + α * wq)) ∧
    (∀ {P : Type} [Fintype P] (w x y : P → ℝ) (h d : ℝ), (∀ p, h ≤ w p) → (∀ p, 0 ≤ x p) →
      ∑ p, x p = d → (∀ p, 0 < x p → w p = h) → (∀ p, 0 ≤ y p) → ∑ p, y p = d →
      ∑ p, w p * x p = d * h ∧ ∑ p, w p * x p ≤ ∑ p, w p * y p) := by sorry

end CarbonPricingTraffic
