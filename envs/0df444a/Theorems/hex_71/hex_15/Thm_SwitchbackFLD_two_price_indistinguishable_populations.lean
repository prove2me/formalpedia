-- Prove2me | Theorems.hex_71.hex_15.Thm_SwitchbackFLD_two_price_indistinguishable_populations
-- name    : SwitchbackFLD.two_price_indistinguishable_populations
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:52:28.592646+00:00
-- url     : https://prove2.me/theorems/71159e99-8fa4-5fce-94e2-37a088d96bcb
-- title:
--   Two admissible populations with identical two-price sales paths
-- statement:
--   Fix the interior price, discount probability and admissible class constants of Theorem 3. There are constants $c,r>0$ such that for every price gap $e\in(0,r)$ there are two admissible populations $P,Q$ whose demand gradients satisfy
--   $$
--   |D_P'(p^*)-D_Q'(p^*)|\ge c.
--   $$
--
--   For every ending probability $\delta\in(0,1)$ the populations have identical total and same-day sales in each period along every price path. The separation $c$ is uniform in the gap, while the populations may depend on the gap.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix C.1, pp. 34–36, matching identities for A and B and footnote 6.

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD

theorem SwitchbackFLD.two_price_indistinguishable_populations (V pstar q Γ d0 ρ ϵ0 H : ℝ) (hp : 0 < pstar ∧ pstar < V)
    (hq : 0 < q ∧ q < 1) (hΓ1 : Γ < 1) (hd0 : 0 < d0) (hρ : 0 < ρ) (hϵ0 : 0 < ϵ0)
    (hΓ0 : 0 < Γ) (hH : 1 ≤ H) (hϵ0small : ϵ0 < min pstar (V - pstar))
    : ∃ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ e : ℝ, 0 < e → e < r →
      ∃ P Q : Population, InClass (twoS pstar) (twoQ q) V Γ d0 ρ ϵ0 H pstar P ∧
        InClass (twoS pstar) (twoQ q) V Γ d0 ρ ϵ0 H pstar Q ∧
        c ≤ |demandGradient P pstar - demandGradient Q pstar| ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (ι : ℕ → Fin 2) (t : ℕ),
          totalSales (twoS pstar e) (twoQ q) δ P ι t = totalSales (twoS pstar e) (twoQ q) δ Q ι t ∧
          sameDaySales (twoS pstar e) (twoQ q) δ P ι t = sameDaySales (twoS pstar e) (twoQ q) δ Q ι t := by sorry
