-- Prove2me | Theorems.hex_75.hex_51.Thm_CarbonPricingTraffic_section_7_robust_minimal_price_margin
-- name    : CarbonPricingTraffic.section_7_robust_minimal_price_margin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:46:06.025331+00:00
-- url     : https://prove2.me/theorems/75517a3f-6ab8-5b2e-ba2b-49ca7d1ddc0b
-- title:
--   Safety margin for the minimal carbon price under model error
-- statement:
--   This result gives a safety margin to add to a carbon price computed from an imperfect travel-time model.
--
--   Let the true travel times $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant emission factors with total emissions $G(z)=\sum_pg_pz_p$, and for every price $t\ge0$ fix a true equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $m$ be the true minimal price at which every equilibrium meets the budget $B$. Assume that below $m$ the true emissions respond to the price at rate at least $\kappa\ge0$:
--   $$G(x(s))-G(x(t))\ge\kappa\,(t-s)\qquad(0\le s\le t\le m).$$
--   A planner uses a nominal model $\hat\tau$ with $|\hat\tau_p(z)-\tau_p(z)|\le\varepsilon$ for all paths $p$ and feasible flows $z$. Let $\delta\ge0$ satisfy
--   $$|P|\,\varepsilon^2\,\|g\|^2\le\mu^2\delta^2.$$
--   If a nominal equilibrium $\hat x\in\mathrm{WE}(\hat\tau+\hat\lambda g)$ at some price $\hat\lambda\ge0$ meets the budget, $G(\hat x)\le B$, then
--   $$\kappa\,(m-\hat\lambda)\le\delta.$$
--
--   So when $\kappa>0$ the true minimal price is at most $\hat\lambda+\delta/\kappa$. A regulator who computes $\hat\lambda$ from the nominal model therefore implements the budget in the true network by charging the extra margin $\delta/\kappa$. That margin is proportional to the model error $\varepsilon$ and inversely proportional to the strength of the emission response.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules under uncertain travel-time parameters); Definition 2.2, p. 9; Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A safety margin for the minimal carbon price under travel-time uncertainty** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7,
p. 40: "It would be useful to develop pricing rules that are robust to ... uncertain travel-time
and emission parameters"; Definition 2.2, p. 9; Lemma 4.1, p. 25). Let the true travel times `τ` be
`μ`-strongly monotone on the feasible set (`μ > 0`), `g` constant emission factors, `xs t ∈
WE(τ + t g)` for `t ≥ 0`, and `m` the true minimal price at which every equilibrium meets `B`.
Assume the true emissions respond at rate `κ ≥ 0` below `m`:
`G(x(s)) − G(x(t)) ≥ κ (t − s)` for `0 ≤ s ≤ t ≤ m`. Let a nominal model `τ̂` satisfy
`|τ̂_p(z) − τ_p(z)| ≤ ε` on feasible flows, and let `δ ≥ 0` with `|P| ε² ‖g‖² ≤ μ² δ²`. If a
nominal equilibrium `x̂ ∈ WE(τ̂ + λ̂ g)` at a price `λ̂ ≥ 0` meets the budget, `G(x̂) ≤ B`, then
`κ (m − λ̂) ≤ δ`: the true minimal price exceeds the nominal price by at most `δ / κ`. -/
theorem section_7_robust_minimal_price_margin (N : Inst) (τ τhat : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B ε δ κ : ℝ) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hε : ∀ z ∈ N.feasible, ∀ ip, |τhat z ip - τ z ip| ≤ ε)
    (hmargin : (Fintype.card N.Path : ℝ) * ε ^ 2 * ∑ ip, g ip ^ 2 ≤ μ ^ 2 * δ ^ 2)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (hdec : ∀ s t, 0 ≤ s → s ≤ t → t ≤ m →
      κ * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t))
    (lhat : ℝ) (hlhat : 0 ≤ lhat) (xhat : N.Flow) (hxhat : xhat ∈ N.WE1 τhat g lhat)
    (hxhatB : N.G1 g xhat ≤ B) :
    κ * (m - lhat) ≤ δ := by sorry

end CarbonPricingTraffic
