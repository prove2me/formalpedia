-- Prove2me | Theorems.hex_85.hex_ec.Thm_AutobidInapprox_signal_opt_le_revenue_cap_capped_surplus_tight
-- name    : AutobidInapprox.signal_opt_le_revenue_cap_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:49:48.966018+00:00
-- url     : https://prove2.me/theorems/85ec9376-7d84-5edd-af38-01b5337735cd
-- title:
--   Tightness: $(M-\gamma)\mathrm{OPT}=(2M-1-\gamma M)\mathrm{Rev}+M(1-\gamma)\,\mathrm{cs}$
-- statement:
--   This result shows that the equilibrium revenue bound
--
--   $$
--   (M-\gamma)\,\mathrm{OPT}\le(2M-1-\gamma M)\,\mathrm{Rev}+M(1-\gamma)\,\mathrm{cs}
--   $$
--
--   under $\gamma$-approximate-signal reserves and cap $M$ is tight. Here $\mathrm{cs}$ is the surplus of the autobidders at the cap.
--
--   **Claim.** For every $M\ge1$ and $\gamma\in[0,1)$ there is an instance with the following properties.
--
--   1. It has two autobidders and two items, cap $M$, and no item reserve prices.
--   2. Its reserve prices are $\gamma$-approximate signals.
--   3. It has a fully allocated autobidding equilibrium with
--
--   $$
--   \mathrm{Wel}=\mathrm{Rev}=M-\gamma,\qquad\mathrm{cs}=0,\qquad\mathrm{OPT}=2M-1-\gamma M.
--   $$
--
--   Hence equality holds. In particular, the guarantee $\mathrm{Rev}\ge\frac{M-\gamma}{2M-1-\gamma M}\mathrm{OPT}$, valid whenever the capped autobidders keep no surplus, cannot be improved.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The revenue bound under γ-signal reserves and cap `M` is tight** (Definition 3.16, p. 17, and
the bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with Definition 2.1, Items 4-5, p. 8). For
every `M ≥ 1` and `γ ∈ [0, 1)` there is an instance with two autobidders and two items, cap `M`, no
item reserve prices and γ-approximate signals as reserve prices, with a fully allocated autobidding
equilibrium of welfare and revenue `M − γ`, zero surplus for the capped autobidders, and optimal
welfare `2M − 1 − γM`, so that
`(M − γ) · OPT = (2M − 1 − γM) · Rev + M (1 − γ) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`. -/
theorem signal_opt_le_revenue_cap_capped_surplus_tight (M γ : ℝ) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ j, ∑ i, x i j = 1) ∧ I.welfare x = M - γ ∧ I.revenue m x = M - γ ∧
      I.optAllocWelfare = 2 * M - 1 - γ * M ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      (I.M - γ) * I.optAllocWelfare =
        (2 * I.M - 1 - γ * I.M) * I.revenue m x + I.M * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
