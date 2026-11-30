-- Prove2me | Theorems.hex_b3.hex_c8.Thm_CorrelatedAuctionComplexity_Main_MemL_ey_single
-- name    : CorrelatedAuctionComplexity.Main.MemL.ey_single
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:21.186084+00:00
-- url     : https://prove2.me/theorems/b3c8fab0-3278-5f80-9e46-d9aec0caf37f
-- title:
--   Etessami–Yannakakis bound for one player
-- statement:
--   Let $S$ be a finite nonempty set of pure strategies, $u:S\to[0,1]$ a payoff vector and $\sigma$ a lottery on $S$. Write $U=\sum_c\sigma_cu_c$ and $\varphi_a=\max(0,u_a-U)$. If $0<\varepsilon\le1$ and Nash's map moves every coordinate by less than $\varepsilon^2/(16|S|^3)$,
--   $$\Bigl|\frac{\sigma_a+\varphi_a}{1+\sum_b\varphi_b}-\sigma_a\Bigr|<\frac{\varepsilon^2}{16|S|^3}\quad\text{for all }a,$$
--   then $u_a\le U+\varepsilon$ for every $a\in S$.
--
--   Applied clone by clone, it turns a weak approximate fixed point of Nash's map into an approximate equilibrium.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 4.7 (proof of Lemma 16) citing Etessami–Yannakakis 2010, Proposition 2.3

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem ey_single {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (u σ : S → ℝ)
    (hu : ∀ a, 0 ≤ u a ∧ u a ≤ 1) (hσ : AGT.IsLottery σ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hfix : ∀ a, |(σ a + max 0 (u a - ∑ c, σ c * u c)) /
        (1 + ∑ b, max 0 (u b - ∑ c, σ c * u c)) - σ a| < ε ^ 2 / (16 * (Fintype.card S : ℝ) ^ 3)) :
    ∀ a, u a ≤ ∑ c, σ c * u c + ε := by sorry

end CorrelatedAuctionComplexity.Main.MemL
