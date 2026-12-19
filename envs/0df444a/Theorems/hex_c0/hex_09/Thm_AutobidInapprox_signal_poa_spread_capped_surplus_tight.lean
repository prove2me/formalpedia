-- Prove2me | Theorems.hex_c0.hex_09.Thm_AutobidInapprox_signal_poa_spread_capped_surplus_tight
-- name    : AutobidInapprox.signal_poa_spread_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:22:42.258843+00:00
-- url     : https://prove2.me/theorems/c0091f9a-d5b9-5a3d-ab4f-1a1e7a1b469a
-- title:
--   Tightness of the signal capped-surplus multiplier spread bounds ($\mathrm{cs}=0$)
-- statement:
--   This result shows that the two capped-surplus bounds with parameter $\kappa$ under $\gamma$-approximate-signal reserves are tight:
--
--   $$
--   (\kappa-\gamma)\,\mathrm{OPT}+(\kappa-1)\,\mathrm{cs}\le(2\kappa-1-\gamma\kappa)\,\mathrm{Wel},\qquad(\kappa-\gamma)\,\mathrm{OPT}\le(2\kappa-1-\gamma\kappa)\,\mathrm{Rev}+\kappa(1-\gamma)\,\mathrm{cs}.
--   $$
--
--   Here $\mathrm{cs}$ is the surplus of the autobidders at the cap.
--
--   **Claim.** Let $M$ be a cap, $\kappa\in[1,M]$ and $\gamma\in[0,1)$. There is an instance with the following properties.
--
--   1. It has two autobidders and two items, cap $M$, and no item reserve prices.
--   2. Its reserve prices are $\gamma$-approximate signals, and its multipliers satisfy $m_i\le\kappa\,m_{i'}$.
--   3. It has a fully allocated autobidding equilibrium with
--
--   $$
--   \mathrm{Wel}=\mathrm{Rev}=\kappa-\gamma,\qquad\mathrm{cs}=0,\qquad\mathrm{OPT}=2\kappa-1-\gamma\kappa.
--   $$
--
--   Hence both bounds hold with equality.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus multiplier spread bounds under γ-signal reserves are tight** (Definition 3.16, p. 17,
and the bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with Definition 2.1, Items 4-5, p. 8).
For every cap `M`, every `κ ∈ [1, M]` and every `γ ∈ [0, 1)` there is an instance with two
autobidders and two items, cap `M`, no item reserve prices, γ-approximate signals as reserve prices
and multipliers satisfying `m_i ≤ κ m_{i'}`, with a fully allocated autobidding equilibrium of welfare and revenue
`κ − γ`, zero surplus `cs` for the autobidders at the cap, and optimal welfare `2κ − 1 − γκ`. Hence
`(κ − γ) · OPT + (κ − 1) · cs ≤ (2κ − 1 − γκ) · Wel` and
`(κ − γ) · OPT ≤ (2κ − 1 − γκ) · Rev + κ (1 − γ) · cs` both hold with equality. -/
theorem signal_poa_spread_capped_surplus_tight (M κ γ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ i i', m i ≤ κ * m i') ∧ (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = κ - γ ∧ I.revenue m x = κ - γ ∧
      I.optAllocWelfare = 2 * κ - 1 - γ * κ ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      (κ - γ) * I.optAllocWelfare + (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) =
        (2 * κ - 1 - γ * κ) * I.welfare x ∧
      (κ - γ) * I.optAllocWelfare =
        (2 * κ - 1 - γ * κ) * I.revenue m x + κ * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
