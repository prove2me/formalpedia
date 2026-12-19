-- Prove2me | Theorems.hex_61.hex_f1.Thm_AutobidInapprox_approx_welfare_opt_limit
-- name    : AutobidInapprox.approx_welfare_opt_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:15.895829+00:00
-- url     : https://prove2.me/theorems/61f13548-0325-538a-a6aa-9190f9d8c5b7
-- title:
--   Optimal welfare over $\beta$-approximate equilibria tends to optimal equilibrium welfare
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Write $\mathrm{Wel}(x)=\sum_{i,j}x_{ij}v_{ij}$. For $\beta\ge0$ let
--
--   $$
--   \overline W(\beta)=\sup\{\mathrm{Wel}(x):(m,x)\text{ is a }\beta\text{-approximate equilibrium}\},\qquad \underline W(\beta)=\inf\{\mathrm{Wel}(x):(m,x)\text{ is a }\beta\text{-approximate equilibrium}\},
--   $$
--
--   (Definition 2.5), and let $W_{\max}$ and $W_{\min}$ be the largest and smallest welfare of an exact autobidding equilibrium (Definition 2.1). Then
--
--   $$
--   \lim_{\beta\to0^+}\overline W(\beta)=W_{\max},\qquad \lim_{\beta\to0^+}\underline W(\beta)=W_{\min}.
--   $$
--
--   So the best (and worst) welfare achievable by approximate equilibria with vanishing slack is exactly the best (and worst) welfare of exact equilibria. Relaxing the equilibrium conditions slightly neither creates significantly better nor significantly worse outcomes. This is the quantitative link between the approximate-equilibrium problems of Section 3 and the exact ones.
--
--   **Formalization Note** The limit is taken along $\beta\to0$ within $\beta\ge0$ (`𝓝[≥] 0`). The suprema and infima are `sSup`/`sInf` of the sets of achieved welfare values.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 2.5 (p. 9), liquid welfare (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical Filter Topology

namespace AutobidInapprox
/-- **Optimal welfare over approximate equilibria converges to optimal equilibrium welfare**
(Definitions 2.1 and 2.5, arXiv:2602.09110v1, pp. 7-9). On an instance without reserve prices, with
at least one autobidder, nonnegative values and cap `M ≥ 1`, as `β → 0⁺` the largest (resp.
smallest) welfare of a `β`-approximate autobidding equilibrium converges to the largest (resp.
smallest) welfare of an exact autobidding equilibrium. -/
theorem approx_welfare_opt_limit {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) :
    Tendsto (fun β : ℝ => sSup {w | ∃ m x, I.IsApproxEquilibrium β m x ∧ w = I.welfare x})
        (𝓝[≥] 0) (𝓝 (sSup {w | ∃ m x, I.IsEquilibrium m x ∧ w = I.welfare x})) ∧
      Tendsto (fun β : ℝ => sInf {w | ∃ m x, I.IsApproxEquilibrium β m x ∧ w = I.welfare x})
        (𝓝[≥] 0) (𝓝 (sInf {w | ∃ m x, I.IsEquilibrium m x ∧ w = I.welfare x})) := by
  sorry

end AutobidInapprox
