-- Prove2me | Theorems.hex_94.hex_b3.Thm_CarbonPricingTraffic_section_7_intertemporal_credit_banking
-- name    : CarbonPricingTraffic.section_7_intertemporal_credit_banking
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:37:27.750788+00:00
-- url     : https://prove2.me/theorems/94b3dff2-fffd-5db9-8961-1399225debc1
-- title:
--   Intertemporal credit banking: a uniform price across periods minimizes total potential
-- statement:
--   The paper names dynamic traffic as a natural next step (Section 7) and cites tradable credit schemes for dynamic flow models (Section 1.2). This theorem gives the simplest intertemporal version of the credit market of Section 5.3: several periods share one credit budget, and credits may be banked across periods.
--
--   Let $S$ be a finite set of periods. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ with a convex potential $\Phi_s$ (Definition 4.1), and constant emission factors $g_s$ with total emission $G_s(y)=\sum_q g_{s,q}\,y_q$. A single credit price $t\ge0$ applies in every period. Let $x_s\in WE_s(t)$ be an equilibrium in each period such that the aggregate cap $B$ is respected and complementary slackness holds:
--   $$\sum_{s\in S}G_s(x_s)\le B,\qquad t\Bigl(B-\sum_{s\in S}G_s(x_s)\Bigr)=0 .$$
--   Then:
--
--   1. The family $(x_s)_{s\in S}$ solves
--   $$\min\Bigl\{\sum_{s}\Phi_s(y_s)\ :\ y_s\in F_s\ \text{for all } s,\ \ \sum_s G_s(y_s)\le B\Bigr\}.$$
--   2. For any split of the cap into period caps $B_s$ with $\sum_s B_s=B$, and any family $(y_s)$ with $y_s\in F_s$ and $G_s(y_s)\le B_s$ (for instance, separate market equilibria of each period), we have $\sum_s\Phi_s(x_s)\le\sum_s\Phi_s(y_s)$.
--
--   A single intertemporal credit market with one uniform price therefore achieves the aggregate emission target at the least total potential, and is at least as efficient as any scheme that fixes a separate cap for every period. This is the network analogue of the efficiency of banking in emissions trading.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (credit schemes for dynamic models [41], [4]); Section 5.3, p. 33 (market equilibria); Proposition 4.1, p. 18

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Intertemporal credit banking: one price across periods is efficient** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40:
"Dynamic traffic … natural next steps"; Section 1.2, p. 8, tradable credits for dynamic models
[41, 4]; market equilibria of Section 5.3, p. 33). Consider finitely many periods `s ∈ S`, each a
static instance `N_s` whose travel times `τ_s` have a convex potential `Φ_s`, with constant emission
factors `g_s`. Let one credit price `t ≥ 0` apply in every period with equilibria `x_s ∈ WE_s(t)`,
such that the aggregate cap `B` is respected, `∑_s G_s(x_s) ≤ B`, with complementary slackness
`t (B − ∑_s G_s(x_s)) = 0`. Then
1. `(x_s)_s` minimizes `∑_s Φ_s(y_s)` over all feasible families with `∑_s G_s(y_s) ≤ B`;
2. in particular, for any split of the cap into period caps `B_s` with `∑_s B_s = B` and any family
   `(y_s)` respecting them (for instance separate per-period market equilibria),
   `∑_s Φ_s(x_s) ≤ ∑_s Φ_s(y_s)`: banking credits across periods weakly beats separate period
   markets. -/
theorem section_7_intertemporal_credit_banking {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (Φ : ∀ s, (N s).Flow → ℝ)
    (hΦ : ∀ s, IsConvexPotential (N s).feasible (Φ s) (τ s)) (g0 : ∀ s, (N s).Path → ℝ)
    (B t : ℝ) (ht : 0 ≤ t) (x : ∀ s, (N s).Flow) (hx : ∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) t)
    (hB : ∑ s, (N s).G1 (g0 s) (x s) ≤ B) (hcs : t * (B - ∑ s, (N s).G1 (g0 s) (x s)) = 0) :
    (∀ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) → ∑ s, (N s).G1 (g0 s) (y s) ≤ B →
      ∑ s, Φ s (x s) ≤ ∑ s, Φ s (y s)) ∧
    (∀ Bs : S → ℝ, ∑ s, Bs s = B → ∀ y : ∀ s, (N s).Flow,
      (∀ s, y s ∈ (N s).feasible ∧ (N s).G1 (g0 s) (y s) ≤ Bs s) →
      ∑ s, Φ s (x s) ≤ ∑ s, Φ s (y s)) := by sorry

end CarbonPricingTraffic
